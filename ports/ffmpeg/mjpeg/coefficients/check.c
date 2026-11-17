/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run the pinned static coefficient readers against their registered Surface
 * replacements, including the decoder's state at an erroneous symbol. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/mjpegdec.c"

#define mjpeg_decode_dc checked_dc
#define decode_block checked_block
#define decode_dc_progressive checked_initial
#define decode_block_progressive checked_ac
#define decode_block_refinement checked_refine
#if TEST_SWAP
#undef HAVE_BIGENDIAN
#define HAVE_BIGENDIAN (!NATIVE_BIG)
#endif
#include "jdct_adapter.h"
#undef mjpeg_decode_dc
#undef decode_block
#undef decode_dc_progressive
#undef decode_block_progressive
#undef decode_block_refinement

static unsigned seed = 0x434f4546;
static char diagnostic[128];
static unsigned random_word(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    return seed ^= seed << 5;
}
static void record_log(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_ERROR)
        vsnprintf(diagnostic, sizeof(diagnostic), format, args);
}

typedef struct Trial {
    int16_t block[64];
    int val, eob;
    uint8_t last;
} Trial;

static void clear_block(int16_t *p) { memset(p, 0, 64 * sizeof(*p)); }

static int execute(int checked, int kind, MJpegDecodeContext *s, Trial *t,
                   uint16_t *quant, int table, int ss, int se, int al)
{
    switch (kind) {
    case 0: return (checked ? checked_dc : mjpeg_decode_dc)(s, table, &t->val);
    case 1: return (checked ? checked_block : decode_block)(s, t->block, 1, table, table, quant);
    case 2: return (checked ? checked_initial : decode_dc_progressive)(s, t->block, 1, table, quant, al);
    case 3: return (checked ? checked_ac : decode_block_progressive)(s, t->block, &t->last, table,
                                                                     quant, ss, se, al, &t->eob);
    default: return (checked ? checked_refine : decode_block_refinement)(s, t->block, &t->last,
                                                                         table, quant, ss, se, al, &t->eob);
    }
}

int main(void)
{
    static const uint8_t lengths[17] = { [4] = 8 };
    static const uint8_t dc[8] = { 0, 1, 8, 12, 15, 16, 17, 255 };
    static const uint8_t ac[8] = { 0, 0xf0, 0x0f, 0x22, 0x31, 0x12, 0xf1, 0xa0 };
    int accepted[5] = {0}, refused[5] = {0};
    MJpegDecodeContext *ref = av_mallocz(sizeof(*ref)), *got = av_malloc(sizeof(*got));
    ref->avctx = avcodec_alloc_context3(NULL);
    ref->bdsp.clear_block = clear_block;
    av_log_set_callback(record_log);
    if (init_default_huffman_tables(ref) < 0) return 1;
    for (int t = 0; t < 3; t++)
        if (ff_mjpeg_build_vlc(&ref->vlcs[t][2], lengths, t ? ac : dc, t == 1, ref->avctx) < 0) return 1;
    *got = *ref;
    for (int test = 0; test < 180000; test++) {
        uint8_t data[384] = {0};
        uint16_t quant[64], wire_quant[64];
        Trial a = {0}, b;
        int kind = test % 5, table = random_word() % 3;
        int ss = 1 + random_word() % 63, se = ss + random_word() % (64 - ss), al = random_word() % 14;
        int size = random_word() % 257, at = random_word() % (size + 9);
        for (int i = 0; i < (size + 7) / 8; i++)
            data[i] = test % 11 == 0 ? 0 : test % 11 == 1 ? 255 : random_word();
        a.last = random_word() % 64;
        a.eob = test % 7 == 0 ? 1 + random_word() % 64 : 0;
        a.val = 1234567;
        for (int i = 0; i < 64; i++) {
            int j = (i * 13 + (test & 8)) & 63;
            ref->permutated_scantable[i] = got->permutated_scantable[i] = j;
            quant[i] = test % 4 == 0 ? random_word() : random_word() & 255;
            a.block[j] = (kind < 3 || (i <= a.last && (random_word() & 3) == 0)) ? random_word() : 0;
            wire_quant[i] = TEST_SWAP ? av_bswap16(quant[i]) : quant[i];
        }
        b = a;
        if (TEST_SWAP)
            for (int i = 0; i < 64; i++) b.block[i] = av_bswap16(b.block[i]);
        ref->last_dc[1] = got->last_dc[1] = random_word();
        init_get_bits(&ref->gb, data, size);
        skip_bits_long(&ref->gb, at);
        got->gb = ref->gb;
        diagnostic[0] = 0;
        int x = execute(0, kind, ref, &a, quant, table, ss, se, al);
        char expected[sizeof(diagnostic)];
        strcpy(expected, diagnostic);
        diagnostic[0] = 0;
        int y = execute(1, kind, got, &b, wire_quant, table, ss, se, al);
        if (TEST_SWAP)
            for (int i = 0; i < 64; i++) b.block[i] = av_bswap16(b.block[i]);
        if (x != y || get_bits_count(&ref->gb) != get_bits_count(&got->gb) ||
            ref->last_dc[1] != got->last_dc[1] || a.eob != b.eob || a.last != b.last ||
            a.val != b.val || memcmp(a.block, b.block, sizeof(a.block)) || strcmp(expected, diagnostic)) {
            fprintf(stderr,"case %d, mode %d, table %d, size %d, start %d, band %d:%d:%d; "
                    "stock %d/%d/%d/%d (%s), checked %d/%d/%d/%d (%s)\n",
                    test, kind, table, size, at, ss, se, al, x, get_bits_count(&ref->gb),
                    a.last, a.eob, expected, y, get_bits_count(&got->gb), b.last, b.eob, diagnostic);
            return 1;
        }
        if (x < 0) refused[kind]++; else accepted[kind]++;
    }
    for (int i = 0; i < 5; i++) printf("%d %d %d\n", i, accepted[i], refused[i]);
    for (int t = 0; t < 3; t++) for (int i = 0; i < 3; i++) ff_vlc_free(&ref->vlcs[t][i]);
    avcodec_free_context(&ref->avctx);
    av_free(ref);
    av_free(got);
    return 0;
}
