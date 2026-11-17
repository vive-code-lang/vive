/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/aac.h"
#include "libavcodec/sbr.h"
#include "libavcodec/aacsbr.h"
#include "libavcodec/aac/aacdec_tab.h"
#include "libavutil/log.h"

static unsigned rebuilds;
static void sbr_make_f_tablelim(SpectralBandReplication *sbr) { rebuilds++; }
#define read_sbr_header stock_header
#include "stock_header.inc"
#undef read_sbr_header
#include "aac_sbr_header_adapter.h"

#define read_sbr_grid stock_grid
#define copy_sbr_grid stock_copy
#define read_sbr_dtdf stock_deltas
#define read_sbr_invf stock_inverse
#define read_sbr_envelope stock_envelope
#define read_sbr_noise stock_noise
#include "stock_spectral.inc"
#undef read_sbr_grid
#undef copy_sbr_grid
#undef read_sbr_dtdf
#undef read_sbr_invf
#undef read_sbr_envelope
#undef read_sbr_noise
#include "aac_sbr_spectral_adapter.h"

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

static int same_channel(const SBRData *a, const SBRData *b)
{
    return !memcmp(a, b, offsetof(SBRData, synthesis_filterbank_samples)) &&
           !memcmp(a->e_a, b->e_a, sizeof(a->e_a)) &&
           !memcmp(a->t_env, b->t_env, sizeof(a->t_env)) &&
           a->t_env_num_env_old == b->t_env_num_env_old &&
           !memcmp(a->t_q, b->t_q, sizeof(a->t_q)) &&
           !memcmp(a->env_facs_q, b->env_facs_q, sizeof(a->env_facs_q)) &&
           !memcmp(a->noise_facs_q, b->noise_facs_q, sizeof(a->noise_facs_q)) &&
           !memcmp(a->temp_shape, b->temp_shape, sizeof(a->temp_shape)) &&
           !memcmp(a->temp_shape_mode, b->temp_shape_mode, sizeof(a->temp_shape_mode));
}

static int spectral(unsigned trial, GetBitContext initial, unsigned *refused)
{
    static AACDecContext ac;
    static SpectralBandReplication streams[2];
    struct { int grid, env, noise, pos; } obs[2] = { 0 };
    int hi = 1 + random_word() % 48, nq = 1 + random_word() % 5;
    memset(diagnostics, 0, sizeof(diagnostics));
    for (variant = 0; variant < 2; variant++) {
        SpectralBandReplication *s = &streams[variant];
        SBRData *d = &s->data[0];
        GetBitContext gb = initial;
        s->bs_amp_res_header = trial & 1;
        s->usac = (trial >> 1) & 1;
        s->bs_coupling = (trial >> 2) & 1;
        s->n[0] = (hi + 1) / 2;
        s->n[1] = hi;
        s->n_q = nq;
        obs[variant].grid = (variant ? read_sbr_grid : stock_grid)(&ac, s, &gb, d);
        if (obs[variant].grid == 0) {
            int independent = (trial >> 3) & 1, channel = (trial >> 4) & 1;
            s->inter_tes = (trial & 32) && d->bs_num_env <= FF_ARRAY_ELEMS(d->temp_shape);
            (variant ? copy_sbr_grid : stock_copy)(&s->data[1], d);
            (variant ? read_sbr_dtdf : stock_deltas)(s, &gb, d, independent);
            (variant ? read_sbr_invf : stock_inverse)(s, &gb, d);
            obs[variant].env = (variant ? read_sbr_envelope : stock_envelope)(&ac, s, &gb, d, channel);
            obs[variant].noise = (variant ? read_sbr_noise : stock_noise)(&ac, s, &gb, d, channel);
        }
        obs[variant].pos = get_bits_count(&gb);
    }
    *refused += obs[0].grid < 0 || obs[0].env < 0 || obs[0].noise < 0;
    return !memcmp(obs, obs + 1, sizeof(*obs)) && !strcmp(diagnostics[0].text, diagnostics[1].text)
           && same_channel(&streams[0].data[0], &streams[1].data[0])
           && same_channel(&streams[0].data[1], &streams[1].data[1]);
}

int main(void)
{
    enum { TRIALS = 24000 };
    static SpectralBandReplication stock, checked;
    uint8_t packet[4096] = { 0 };
    unsigned errors = 0, calls = 0, bad_grids = 0;
    ff_aacdec_common_init_once();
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
        if (!spectral(trial, start, &bad_grids)) {
            fprintf(stderr, "SBR spectral state differs at trial %u, logs '%s'/'%s'\n", trial,
                    diagnostics[0].text, diagnostics[1].text);
            return 1;
        }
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
    printf("%u SBR spectral payloads (%u refusals), fixed=%d\n", TRIALS, bad_grids, USE_FIXED);
    return 0;
}
