/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Compare FFmpeg's compiled CABAC reader and the actual Surface block adapter. */
#include "libavcodec/h264_cabac.c"
#include "libavutil/mem.h"
#define main ffmpeg_cabac_selftest
#include "libavcodec/tests/cabac.c"
#undef main
#define decode_cabac_residual_dc checked_residual_dc
#define decode_cabac_residual_dc_422 checked_residual_dc_422
#define decode_cabac_residual_nondc checked_residual_nondc
#include "avc_cabac_residual_adapter.h"
#undef decode_cabac_residual_dc
#undef decode_cabac_residual_dc_422
#undef decode_cabac_residual_nondc

static uint32_t seed = 0xbe264;
static uint32_t draw(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

typedef struct Side {
    H264Context h;
    H264SliceContext sl;
    uint16_t pattern;
    uint32_t block[128];
} Side;

static void decode(Side *s, int checked, int dc, int chroma422, int cat, int n,
                   const uint8_t *scan, const uint32_t *qmul, int size)
{
    int16_t *block = (int16_t *)s->block;
    if (!dc) {
        if (checked) checked_residual_nondc(&s->h, &s->sl, block, cat, n, scan, qmul, size);
        else         decode_cabac_residual_nondc(&s->h, &s->sl, block, cat, n, scan, qmul, size);
    } else if (chroma422) {
        if (checked) checked_residual_dc_422(&s->h, &s->sl, block, cat, n, scan, size);
        else         decode_cabac_residual_dc_422(&s->h, &s->sl, block, cat, n, scan, size);
    } else {
        if (checked) checked_residual_dc(&s->h, &s->sl, block, cat, n, scan, size);
        else         decode_cabac_residual_dc(&s->h, &s->sl, block, cat, n, scan, size);
    }
}

/* Pass the opposite native byte order through the same logical coefficient
 * worker. The independent C result stays in this machine's representation. */
static void reversed(Side *s, int dc, int chroma422, int cat, int n,
                     const uint8_t *scan, const uint32_t *qmul, int count)
{
    FFCabacView src = ff_vive_cabac_input(&s->sl.cabac);
    uint32_t other[64];
    uint64_t low, range, used, pattern;
    for (int i = 0; i < 64; ++i)
        other[i] = av_bswap32(qmul[i]);
    if (!vive_avc_cabac_residual(src.data, src.size, s->sl.cabac_state, sizeof(s->sl.cabac_state),
            s->sl.non_zero_count_cache, sizeof(s->sl.non_zero_count_cache), (uint8_t *)s->block,
            sizeof(s->block), scan, count, (uint8_t *)other, dc ? 0 : sizeof(other),
            (uint32_t)s->sl.cabac.low, s->sl.cabac.range, src.end, ff_vive_cabac_read_mode(),
            MB_FIELD(&s->sl), cat, n, scan8[n], count, dc, chroma422, CHROMA444((&s->h)),
            s->h.pixel_shift, !HAVE_BIGENDIAN, (uint32_t)s->sl.left_cbp, (uint32_t)s->sl.top_cbp,
            &low, &range, &used, &pattern))
        abort();
    ff_vive_cabac_advance(&s->sl.cabac, low, range, used);
    s->pattern |= pattern;
    if (s->h.pixel_shift) {
        for (int i = 0; i < 128; ++i)
            s->block[i] = av_bswap32(s->block[i]);
    } else {
        uint16_t *block = (uint16_t *)s->block;
        for (int i = 0; i < 256; ++i)
            block[i] = av_bswap16(block[i]);
    }
}

/* Generate the rare escape magnitudes with FFmpeg's own arithmetic encoder.
 * A legal first significant coefficient terminates the scan immediately. */
static int escape_cases(Side *a, Side *b)
{
    int cases = 0;
    for (unsigned width = 0; width <= 23; ++width) {
        for (unsigned variant = 0; variant < 16; ++variant) {
            int dc = variant & 1, shift = (variant >> 1) & 1, sign = (variant >> 2) & 1;
            unsigned tail = draw() & ((1U << width) - 1);
            unsigned abs = (1U << width) + tail + 14U;
            uint8_t bytes[256] = {0}, states[1024] = {0}, scan[16] = {0};
            uint32_t q[16] = {variant & 8 ? 0xf190e7bb : 91};
            int cat = dc ? 0 : 2, n = dc ? LUMA_DC_BLOCK_INDEX : 0;
            CABACTestContext enc;
            init_cabac_encoder(&enc, bytes, sizeof(bytes));
            put_cabac(&enc, &states[dc ? 85 : 93], 1);
            put_cabac(&enc, &states[dc ? 105 : 134], 1);
            put_cabac(&enc, &states[dc ? 166 : 195], 1);
            put_cabac(&enc, &states[dc ? 228 : 248], 1);
            for (int j = 0; j < 13; ++j)
                put_cabac(&enc, &states[dc ? 232 : 252], 1);
            for (unsigned j = 0; j < width; ++j)
                put_cabac_bypass(&enc, 1);
            /* At the capped prefix FFmpeg consumes this bit even when set. */
            put_cabac_bypass(&enc, width == 23 && (variant & 8));
            for (unsigned j = width; j; --j)
                put_cabac_bypass(&enc, (tail >> (j - 1)) & 1);
            put_cabac_bypass(&enc, sign);
            for (unsigned j = 0; j < 16; ++j)
                put_cabac_bypass(&enc, 0);
            int length = put_cabac_terminate(&enc, 1);
            if (ff_init_cabac_decoder(&a->sl.cabac, bytes, length))
                return -1;
            b->sl.cabac = a->sl.cabac;
            memset(a->sl.cabac_state, 0, sizeof(a->sl.cabac_state));
            memset(b->sl.cabac_state, 0, sizeof(b->sl.cabac_state));
            memset(a->sl.non_zero_count_cache, 0, sizeof(a->sl.non_zero_count_cache));
            memset(b->sl.non_zero_count_cache, 0, sizeof(b->sl.non_zero_count_cache));
            memset(a->block, 0, sizeof(a->block));
            memset(b->block, 0, sizeof(b->block));
            a->sl.mb_field_decoding_flag = b->sl.mb_field_decoding_flag = 0;
            a->sl.left_cbp = b->sl.left_cbp = a->sl.top_cbp = b->sl.top_cbp = 0;
            a->h.pixel_shift = b->h.pixel_shift = shift;
            decode(a, 0, dc, 0, cat, n, scan, q, 16);
            decode(b, 1, dc, 0, cat, n, scan, q, 16);
            uint32_t value = sign ? -abs : abs;
            int32_t expected = dc ? (int32_t)value : (int32_t)(value * q[0] + 32) >> 6;
            if (!shift)
                expected = (int16_t)expected;
            int32_t got = shift ? (int32_t)a->block[0] : *(int16_t *)a->block;
            if (got != expected || memcmp(a->block, b->block, sizeof(a->block)) ||
                a->sl.cabac.low != b->sl.cabac.low || a->sl.cabac.range != b->sl.cabac.range ||
                a->sl.cabac.bytestream != b->sl.cabac.bytestream ||
                memcmp(a->sl.cabac_state, b->sl.cabac_state, sizeof(a->sl.cabac_state))) {
                fprintf(stderr, "escape width %u variant %u: expected %d, stock %d, checked %u\n",
                        width, variant, expected, got, b->block[0]);
                return -1;
            }
            ++cases;
        }
    }
    return cases;
}

int main(void)
{
    Side *a = av_mallocz(sizeof(*a)), *b = av_mallocz(sizeof(*b));
    SPS sps = {0};
    a->h.ps.sps = b->h.ps.sps = &sps;
    a->h.cbp_table = &a->pattern;
    b->h.cbp_table = &b->pattern;
    int absent = 0, present = 0, negative = 0, positive = 0;
    for (int iteration = 0; iteration < 20000; iteration++) {
        int cat = iteration % 14;
        int plane = cat >= 10 ? 2 : cat >= 6 ? 1 : 0;
        int dc = cat == 0 || cat == 3 || cat == 6 || cat == 10;
        int chroma422 = cat == 3 && (draw() & 1);
        int wide = cat == 5 || cat == 9 || cat == 13;
        int size = dc ? (cat == 3 ? (chroma422 ? 8 : 4) : 16)
                      : (wide ? 64 : (cat == 2 || cat == 8 || cat == 12) ? 16 : 15);
        int n = dc ? (cat == 3 ? CHROMA_DC_BLOCK_INDEX + (draw() & 1) : LUMA_DC_BLOCK_INDEX + plane)
                   : plane * 16 + (wide ? 4 * (draw() & 3) : draw() & 15);
        uint8_t bytes[512 + AV_INPUT_BUFFER_PADDING_SIZE], order[64];
        uint32_t qmul[64];
        for (size_t i = 0; i < sizeof(bytes); i++)
            bytes[i] = (iteration % 19) ? draw() : 0;
        bytes[iteration & 1] &= 0xfd;   /* a valid arithmetic initial offset */
        uint8_t *src = bytes + (iteration & 1);
        int length = iteration % 19 ? 510 : 5 + (iteration & 1);
        if (ff_init_cabac_decoder(&a->sl.cabac, src, length) < 0)
            return 2;
        b->sl.cabac = a->sl.cabac;
        for (int i = 0; i < sizeof(a->sl.cabac_state); i++)
            a->sl.cabac_state[i] = iteration % 19 ? draw() & 127 : 124;
        memcpy(b->sl.cabac_state, a->sl.cabac_state, sizeof(b->sl.cabac_state));
        for (int i = 0; i < sizeof(a->sl.non_zero_count_cache); i++)
            a->sl.non_zero_count_cache[i] = draw() % 3 ? 0 : draw() & 63;
        memcpy(b->sl.non_zero_count_cache, a->sl.non_zero_count_cache, sizeof(b->sl.non_zero_count_cache));
        for (int i = 0; i < 64; i++) {
            qmul[i] = iteration % 7 ? (draw() & 0x7fff) + 1 : draw();
            order[i] = i;
        }
        for (int i = wide ? 63 : 15; i; i--) {
            int j = draw() % (i + 1);
            FFSWAP(uint8_t, order[i], order[j]);
        }
        const uint8_t *scan = cat == 3 ? (chroma422 ? ff_h264_chroma422_dc_scan : ff_h264_chroma_dc_scan)
                                       : order + (size == 15);
        sps.chroma_format_idc = plane ? 3 : chroma422 ? 2 : 1 + (draw() % 3);
        a->h.pixel_shift = b->h.pixel_shift = draw() & 1;
        a->sl.mb_field_decoding_flag = b->sl.mb_field_decoding_flag = draw() & 1;
        a->sl.left_cbp = b->sl.left_cbp = draw();
        a->sl.top_cbp = b->sl.top_cbp = draw();
        a->pattern = b->pattern = draw() & 0x3f;
        memset(a->block, 0, sizeof(a->block));
        memset(b->block, 0, sizeof(b->block));
        decode(a, 0, dc, chroma422, cat, n, scan, qmul, size);
        if (iteration % 5)
            decode(b, 1, dc, chroma422, cat, n, scan, qmul, size);
        else
            reversed(b, dc, chroma422, cat, n, scan, qmul, size);
        int bins = memcmp(a->sl.cabac_state, b->sl.cabac_state, sizeof(a->sl.cabac_state));
        int cache = memcmp(a->sl.non_zero_count_cache, b->sl.non_zero_count_cache, sizeof(a->sl.non_zero_count_cache));
        if (a->sl.cabac.low != b->sl.cabac.low || a->sl.cabac.range != b->sl.cabac.range ||
            a->sl.cabac.bytestream != b->sl.cabac.bytestream || a->pattern != b->pattern ||
            bins || cache || memcmp(a->block, b->block, sizeof(a->block))) {
            fprintf(stderr, "case %d category %d, n %d max %d: CABAC %x/%d/%td vs %x/%d/%td; "
                    "contexts %d cache %d pattern %x/%x\n", iteration, cat, n, size,
                    a->sl.cabac.low, a->sl.cabac.range, a->sl.cabac.bytestream - src,
                    b->sl.cabac.low, b->sl.cabac.range, b->sl.cabac.bytestream - src,
                    bins, cache, a->pattern, b->pattern);
            return 1;
        }
        int used = a->sl.non_zero_count_cache[scan8[n]];
        absent += !used;
        present += !!used;
        for (int i = 0; i < 128; ++i) {
            int32_t v = a->h.pixel_shift ? (int32_t)a->block[i] : ((int16_t *)a->block)[i];
            positive += v > 0;
            negative += v < 0;
        }
    }
    int tails = escape_cases(a, b);
    av_free(a);
    av_free(b);
    printf("%d computed, %d absent residual blocks; %d positive and %d negative levels match stock (4,000 opposite-endian blocks)\n",
           present, absent, positive, negative);
    printf("%d authored coefficient escapes and sign/quantization boundaries match\n", tails);
    return tails < 0 || !present || !absent || !positive || !negative;
}
