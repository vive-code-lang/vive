/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/mem.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned allocation, fail_at;
static void *test_array(size_t count, size_t width)
{
    ++allocation;
    return fail_at == allocation ? NULL : av_malloc_array(count, width);
}

#define av_malloc_array test_array
#define put_dc stock_put_dc
#define filter181 stock_filter181
#define guess_dc stock_guess_dc
#define h_block_filter stock_h_filter
#define v_block_filter stock_v_filter
#include "libavcodec/error_resilience.c"
#undef put_dc
#undef filter181
#undef guess_dc
#undef h_block_filter
#undef v_block_filter
#include "pixels_adapter.h"
#undef av_malloc_array

enum { DCELLS = 256, MBS = 100, MVS = 1024, PLANE = 11000 };
static uint32_t seed = 0x63a288b7;
static unsigned random_word(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    return seed ^= seed << 5;
}

static void equal(const char *stage, int trial, const void *a, const void *b, size_t size)
{
    if (memcmp(a, b, size)) {
        const uint8_t *x = a, *y = b;
        size_t i = 0;
        while (x[i] == y[i]) ++i;
        fprintf(stderr, "trial %d %s byte %zu: stock %u Surface %u\n", trial, stage, i, x[i], y[i]);
        exit(1);
    }
}

static uint8_t *row_zero(uint8_t *data, ptrdiff_t stride, int rows)
{
    return data + 17 + (stride < 0 ? (rows - 1) * -stride : 0);
}

int main(void)
{
    static uint8_t a[3][PLANE], b[3][PLANE], errors[MBS];
    static uint32_t types[MBS];
    static int16_t mv[MVS][2], dc[3][DCELLS], ref[DCELLS], out[DCELLS];
    AVCodecContext av = {0};
    AVFrame frame = {0};
    ERContext s = {.avctx = &av, .cur_pic = {.f = &frame, .mb_type = types},
                   .error_status_table = errors, .quarter_sample = 1};
    s.cur_pic.motion_val[0] = mv;
    av_log_set_level(AV_LOG_QUIET);
    for (int t = 0; t < 1536; ++t) {
        int mw = s.mb_width = 1 + random_word() % 6, mh = s.mb_height = 1 + random_word() % 5;
        s.mb_stride = mw + 1 + random_word() % 3;
        s.b8_stride = 2 * mw + 1;
        av.codec_id = t & 1 ? AV_CODEC_ID_H264 : AV_CODEC_ID_MPEG4;
        int luma = (t >> 1) & 1, w = mw << luma, h = mh << luma;
        if (w > 1 && t % 3 == 0) --w;
        if (h > 1 && t % 5 == 0) --h;
        ptrdiff_t ds = luma ? s.b8_stride : s.mb_stride;
        for (int i = 0; i < MBS; ++i) {
            types[i] = t % 7 ? random_word() & 127 : MB_TYPE_INTRA4x4;
            errors[i] = t % 7 ? random_word() & 15 : ER_MB_ERROR;
        }
        for (int i = 0; i < MVS; ++i)
            for (int j = 0; j < 2; ++j)
                mv[i][j] = t % 4 == 0 ? 0 : t % 4 == 1 ? (int)(i % 3) - 1 : (int16_t)random_word();
        for (int p = 0; p < 3; ++p) {
            s.dc_val[p] = dc[p];
            frame.linesize[p] = (mw * (p ? 8 : 16) + 3 + 2 * p) * ((t >> p) & 1 ? -1 : 1);
            for (int i = 0; i < DCELLS; ++i)
                dc[p][i] = t % 9 ? (int16_t)random_word() : (i & 1 ? INT16_MIN : INT16_MAX);
            for (int i = 0; i < PLANE; i++)
                a[p][i] = t % 8 ? random_word() : (i & 8 ? 255 : 0);
        }
        memcpy(b, a, sizeof(a));
        uint8_t *ap[3], *bp[3];
        int mx = random_word() % mw, my = random_word() % mh;
        for (int p = 0; p < 3; ++p) {
            int side = p ? 8 : 16;
            ptrdiff_t stride = frame.linesize[p];
            ap[p] = row_zero(a[p], stride, side * mh) + side * (mx + my * stride);
            bp[p] = row_zero(b[p], stride, side * mh) + side * (mx + my * stride);
        }
        stock_put_dc(&s, ap[0], t % 4 ? ap[1] : NULL, t % 4 ? ap[2] : NULL, mx, my);
        put_dc(&s, bp[0], t % 4 ? bp[1] : NULL, t % 4 ? bp[2] : NULL, mx, my);
        equal("put_dc", t, a, b, sizeof(a));

        memcpy(ref, dc[0], sizeof(ref));
        memcpy(out, dc[0], sizeof(out));
        ptrdiff_t fs = t & 1 ? -ds : ds;
        int base = fs < 0 ? (h - 1) * ds : 0;
        stock_filter181(ref + base, w, h, fs);
        filter181(out + base, w, h, fs);
        equal("filter181", t, ref, out, sizeof(ref));

        fail_at = t < 2 ? t + 1 : 0;
        allocation = 0;
        stock_guess_dc(&s, ref, w, h, ds, luma);
        if (allocation != 2) return 1;
        allocation = 0;
        guess_dc(&s, out, w, h, ds, luma);
        if (allocation != 2) return 1;
        fail_at = 0;
        equal("guess_dc", t, ref, out, sizeof(ref));

        ptrdiff_t pitch = (8 * w + 5) * (t & 1 ? -1 : 1);
        uint8_t *pa = row_zero(a[0], pitch, 8 * h), *pb = row_zero(b[0], pitch, 8 * h);
        stock_h_filter(&s, pa, w, h, pitch, luma);
        h_block_filter(&s, pb, w, h, pitch, luma);
        equal("h_block_filter", t, a[0], b[0], PLANE);
        stock_v_filter(&s, pa, w, h, pitch, luma);
        v_block_filter(&s, pb, w, h, pitch, luma);
        equal("v_block_filter", t, a[0], b[0], PLANE);
    }
    puts("1536 pictures matched stock after each of five ER pixel operations");
    return 0;
}
