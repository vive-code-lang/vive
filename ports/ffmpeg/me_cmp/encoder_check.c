/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare encoder callback effects as well as the score. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#define dct_sad8x8_c stock_dct_sad
#define dct_max8x8_c stock_dct_max
#define quant_psnr8x8_c stock_psnr
#define rd8x8_c stock_rd
#define bit8x8_c stock_bits
#define dct264_sad8x8_c stock_264
#include "libavcodec/me_cmp.c"
#undef dct_sad8x8_c
#undef dct_max8x8_c
#undef quant_psnr8x8_c
#undef rd8x8_c
#undef bit8x8_c
#undef dct264_sad8x8_c
#include "encoder_adapter.h"

typedef struct Event {
    int kind, a, b, c;
    int16_t block[64];
    uint8_t pixels[2][64];
} Event;
typedef struct Call {
    Event trace[8];
    int count, result, last, intra, scale, escape;
} Call;

static uint8_t lengths[4][64 * 128], dc[512];
static MPVEncContext encoder;
static Call *active;
static unsigned trial;

static Event *record(int kind)
{
    Event *e = &active->trace[active->count++];
    e->kind = kind;
    return e;
}

static void samples(uint8_t *out, const uint8_t *src, ptrdiff_t pitch)
{
    for (int y = 0; y < 8; y++, src += pitch) memcpy(out + 8 * y, src, 8);
}

static void diff(int kind, int16_t *block, const uint8_t *a, const uint8_t *b, ptrdiff_t pitch)
{
    Event *e = record(kind);
    e->a = pitch; e->b = encoder.c.mb_intra;
    samples(e->pixels[0], a, pitch); samples(e->pixels[1], b, pitch);
    for (int i = 0; i < 64; i++) block[i] = e->pixels[0][i] - e->pixels[1][i];
}
static void unaligned(int16_t *block, const uint8_t *a, const uint8_t *b, ptrdiff_t pitch)
{
    diff('U', block, a, b, pitch);
}
static void aligned(int16_t *block, const uint8_t *a, const uint8_t *b, ptrdiff_t pitch)
{
    diff('A', block, a, b, pitch);
}
static void fdct(int16_t *block)
{
    memcpy(record('F')->block, block, 128);
    for (int i = 0; i < 64; i++) block[i] = block[i] * (i % 7 + 1);
    if (!(trial % 7)) block[7] = INT16_MIN;
}
static int absolute_sum(const int16_t *block)
{
    memcpy(record('S')->block, block, 128);
    int n = 7;
    for (int i = 0; i < 64; i++) n += abs(block[i]);
    return n;
}
static int quant(MPVEncContext *s, int16_t *block, int index, int scale, int *overflow)
{
    static const int positions[] = { -1, 0, 1, 2, 62, 63, 13, 36 };
    static const int levels[] = { -65, -64, -63, -1, 1, 62, 63, 64, 65, 186 };
    Event *e = record('Q');
    e->a = index; e->b = scale; e->c = s->c.mb_intra;
    memcpy(e->block, block, 128);
    memset(block, 0, 128);
    int last = positions[trial % 8];
    s->c.mb_intra = (trial / 2) & 1;
    if (s->c.mb_intra) block[0] = (int)(trial % 512) - 256;
    for (int i = !!s->c.mb_intra; i <= last; i++)
        if (i == last || (i + trial / 8) % (2 + trial % 9) == 0)
            block[s->c.intra_scantable.permutated[i]] = levels[(i + trial / 8) % 10];
    s->ac_esc_length += 19;
    s->c.qscale = 1 + (scale + 4) % 31;
    s->inter_ac_vlc_length = lengths[trial & 1 ? 2 : 0];
    *overflow = 0;
    return last;
}
static void unquant(int kind, const MPVContext *s, int16_t *block, int index, int scale)
{
    Event *e = record(kind); e->a = index; e->b = scale; e->c = s->block_last_index[0];
    memcpy(e->block, block, 128);
    for (int i = 0; i < 64; i++) block[i] = block[i] * (1 + scale % 3);
}
static void intra(const MPVContext *s, int16_t *block, int index, int scale)
{
    unquant('I', s, block, index, scale);
}
static void inter(const MPVContext *s, int16_t *block, int index, int scale)
{
    unquant('P', s, block, index, scale);
}
static void idct_add(uint8_t *dst, ptrdiff_t pitch, int16_t *block)
{
    Event *e = record('+'); e->a = pitch;
    memcpy(e->block, block, 128); samples(e->pixels[0], dst, pitch);
    for (int y = 0; y < 8; y++, dst += pitch)
        for (int x = 0; x < 8; x++)
            dst[x] = av_clip_uint8((int)dst[x] + block[y * 8 + x]);
}
static int distortion(MPVEncContext *ctx, const uint8_t *a, const uint8_t *b,
                      ptrdiff_t pitch, int height)
{
    Event *e = record('E'); e->a = pitch; e->b = height; e->c = !!ctx;
    samples(e->pixels[0], a, pitch); samples(e->pixels[1], b, pitch);
    int score = 17;
    for (int i = 0; i < 64; i++) {
        int d = e->pixels[0][i] - e->pixels[1][i];
        score += d * d;
    }
    encoder.c.qscale = 1 + (trial + 5) % 31;
    return score;
}
static void setup(void)
{
    memset(&encoder, 0, sizeof(encoder));
    encoder.pdsp.diff_pixels_unaligned = unaligned; encoder.pdsp.diff_pixels = aligned;
    encoder.fdsp.fdct = fdct; encoder.sum_abs_dctelem = absolute_sum;
    encoder.dct_quantize = quant; encoder.c.dct_unquantize_intra = intra;
    encoder.c.dct_unquantize_inter = inter; encoder.c.idsp.idct_add = idct_add;
    encoder.sse_cmp[1] = distortion;
    encoder.intra_ac_vlc_length = lengths[0]; encoder.intra_ac_vlc_last_length = lengths[1];
    encoder.inter_ac_vlc_length = lengths[2]; encoder.inter_ac_vlc_last_length = lengths[3];
    encoder.luma_dc_vlc_length = dc; encoder.ac_esc_length = 14 + (trial % 6);
    encoder.c.qscale = 1 + trial % 31; encoder.c.mb_intra = trial & 1;
    encoder.c.block_last_index[0] = -19;
    for (int i = 1; i < 64; i++)
        encoder.c.intra_scantable.permutated[i] = 1 + (i - 1) * (trial & 1 ? 32 : 1) % 63;
}
int main(void)
{
    static const me_cmp_func metrics[][2] = {
        {stock_dct_sad, dct_sad8x8_c}, {stock_dct_max, dct_max8x8_c},
        {stock_psnr, quant_psnr8x8_c}, {stock_bits, bit8x8_c}, {stock_rd, rd8x8_c},
#if CONFIG_GPL
        {stock_264, dct264_sad8x8_c},
#endif
    };
    for (int t = 0; t < 4; t++)
        for (int i = 0; i < 64 * 128; i++) lengths[t][i] = 1 + (i * 23 + i / 128 * 9 + 7 * t) % 29;
    for (int i = 0; i < 512; i++) dc[i] = 1 + (i * 17) % 21;
    unsigned cases = 0, events = 0;
    for (trial = 0; trial < 512; trial++) {
        uint8_t a[8 * 43 + 7], b[8 * 43 + 7];
        ptrdiff_t pitch = 8 + trial % 36;
        for (size_t i = 0; i < sizeof(a); i++) {
            a[i] = (trial * 251 + i * 13) ^ (i >> 3);
            b[i] = (trial * 31 + i * 5) ^ (i >> 4);
        }
        size_t offset = trial % 7;
        if (trial & 2) { offset += pitch * 7; pitch = -pitch; }
        for (unsigned m = 0; m < FF_ARRAY_ELEMS(metrics); m++) {
            Call pair[2] = {0};
            for (int k = 0; k < 2; k++) {
                setup(); active = &pair[k];
                active->result = metrics[m][k](&encoder, a + offset, b + offset, pitch, 8);
                active->last = encoder.c.block_last_index[0];
                active->intra = encoder.c.mb_intra; active->scale = encoder.c.qscale;
                active->escape = encoder.ac_esc_length;
            }
            if (memcmp(pair, pair + 1, sizeof(*pair))) {
                fprintf(stderr, "trial %u metric %u: score %d/%d, events %d/%d\n", trial, m,
                        pair[0].result, pair[1].result, pair[0].count, pair[1].count);
                return 1;
            }
            cases++; events += pair[0].count;
        }
    }
    printf("%u MPEG encoder comparisons and %u stateful transform/quantizer callbacks matched (GPL=%d)\n",
           cases, events, CONFIG_GPL);
    return 0;
}
