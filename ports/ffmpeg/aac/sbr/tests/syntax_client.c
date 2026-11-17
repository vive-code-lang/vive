/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/aac.h"
#include "libavcodec/sbr.h"
#include "libavcodec/aacsbr.h"
#include "libavutil/log.h"

static unsigned rebuilds;
static void sbr_make_f_tablelim(SpectralBandReplication *sbr) { rebuilds++; }
#define read_sbr_header stock_header
#include "stock_header.inc"
#undef read_sbr_header
#include "aac_sbr_header_adapter.h"

int stock_ps(void *, GetBitContext *, PSCommonContext *, int);
void stock_ps_init(void);

struct Diagnostic {
    PSCommonContext state;
    char text[144];
};
static struct Diagnostic diagnostics[2];
static int variant;
static PSCommonContext ps[2];

static void capture(void *ctx, int level, const char *fmt, va_list ap)
{
    struct Diagnostic *d = &diagnostics[variant];
    d->state = ps[variant];
    vsnprintf(d->text, sizeof(d->text), fmt, ap);
}

static uint32_t random_word(void)
{
    static uint32_t seed = 0x55f3bca2;
    seed ^= seed << 13;
    seed ^= seed >> 17;
    return seed ^= seed << 5;
}

int main(void)
{
    enum { TRIALS = 24000 };
    static SpectralBandReplication stock, checked;
    uint8_t packet[4096] = { 0 };
    unsigned errors = 0, calls = 0;
    stock_ps_init(); ff_ps_init_common();
    av_log_set_callback(capture);
    for (unsigned trial = 0; trial < TRIALS; trial++) {
        GetBitContext start, a, b;
        int bits = random_word() % 1008, prefix = random_word() % 8;
        int budget = random_word() % (bits + 2);
        int usac = trial & 1;
        for (int i = 0; i < 128; i++) packet[i] = random_word();
        memset(packet + (bits + 7) / 8, 0, 128 - (bits + 7) / 8);
        init_get_bits(&start, packet, bits);
        skip_bits_long(&start, prefix);
        for (unsigned repeat = 0; repeat < 2; repeat++) {
            a = b = start;
            stock.reset = checked.reset = trial % 3 == 0;
            stock.bs_limiter_bands = checked.bs_limiter_bands = trial % 4;
            rebuilds = 0;
            unsigned first = stock_header(&stock, &a, usac), stock_rebuilds = rebuilds;
            rebuilds = 0;
            unsigned second = read_sbr_header(&checked, &b, usac);
            if (first != second || get_bits_count(&a) != get_bits_count(&b) ||
                stock_rebuilds != rebuilds || memcmp(&stock, &checked, offsetof(SpectralBandReplication, bs_coupling))) {
                fprintf(stderr, "SBR header differs at trial %u, repeat %u\n", trial, repeat);
                return 1;
            }
            calls += stock_rebuilds;
        }
        if (trial % 13 == 0) memset(ps, 0, sizeof(ps));
        a = b = start;
        memset(diagnostics, 0, sizeof(diagnostics));
        variant = 0;
        int used = stock_ps(NULL, &a, &ps[0], budget);
        variant = 1;
        int actual = ff_ps_read_data(NULL, &b, &ps[1], budget);
        if (actual != used || get_bits_count(&a) != get_bits_count(&b) ||
            memcmp(ps, ps + 1, sizeof(*ps)) ||
            memcmp(diagnostics, diagnostics + 1, sizeof(*diagnostics))) {
            fprintf(stderr, "PS trial %u, %d bits/budget %d: returned %d/%d, cursor %d/%d, logs '%s'/'%s'\n",
                    trial, bits, budget, used, actual, get_bits_count(&a), get_bits_count(&b),
                    diagnostics[0].text, diagnostics[1].text);
            return 1;
        }
        errors += diagnostics[0].text[0] != 0;
    }
    printf("%u SBR headers (%u limiter rebuilds), %u PS histories (%u refusals), fixed=%d\n",
           2 * TRIALS, calls, TRIALS, errors, USE_FIXED);
    return 0;
}
