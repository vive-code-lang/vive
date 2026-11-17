/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/imgutils.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static void number(int n) { fwrite(&n, sizeof(n), 1, stdout); }

static void transfer_planes(void)
{
    uint8_t *in = av_malloc(1024), *out = av_malloc(1024);
    assert(in && out);
    static const int widths[] = { 1, 3, 31, 64, 65, 127 };
    for (unsigned i = 0; i < 1024; i++) in[i] = (uint8_t)(19 * i + i / 3);
    int actual = av_get_cpu_flags();
    for (int dispatch = 0; dispatch < 2; dispatch++) {
        av_force_cpu_flags(dispatch ? actual : 0);
        for (unsigned i = 0; i < sizeof(widths) / sizeof(*widths); i++)
            for (int reverse = 0; reverse <= 1; reverse++) {
                int pitch = reverse ? -128 : 128;
                int offset = reverse ? 640 : 0;
                memset(out, 0x5d, 1024);
                av_image_copy_plane_uc_from(out + offset, pitch, in + offset, pitch, widths[i], 6);
                fwrite(out, 1, 1024, stdout);
            }
    }
    av_force_cpu_flags(-1);

    /* Rows have disjoint source and destination bytes, but they belong to
     * the same allocation and an earlier write supplies a later read. */
    memcpy(out, in, 1024);
    av_image_copy_plane(out + 17, 17, out, 17, 13, 9);
    fwrite(out, 1, 192, stdout);
    memcpy(out, in, 1024);
    av_image_copy_plane(out + 136, -17, out + 153, -17, 13, 9);
    fwrite(out, 1, 192, stdout);
    av_free(out);
    av_free(in);
}

/* AVImage's narrow copy snapshots its int strides. Packing a plane reads its
 * source stride after every row, including when the caller writes into it. */
static void stride_storage(void)
{
    int lines[8] = { 4, 8, 8, 0 };
    const int replace = 16;
    uint8_t in[3][64], out[2][16] = {{0}};
    for (int c = 0; c < 3; c++)
        for (int i = 0; i < 64; i++) in[c][i] = c * 33 + i;
    memcpy(in[0], &replace, sizeof(replace));
    memcpy(in[0] + 4, &replace, sizeof(replace));
    const uint8_t *src[4] = {in[0], in[1], in[2], NULL};
    uint8_t *dst[4] = {(uint8_t *)(lines + 1), out[0], out[1], NULL};
    int dp[4] = { 4, 4, 4, 0 };
    av_image_copy(dst, dp, src, lines, AV_PIX_FMT_GBRP, 4, 2);
    assert(lines[1] == 16 && lines[2] == 16);
    assert(!memcmp(out[0] + 4, in[1] + 8, 4));
    assert(!memcmp(out[1] + 4, in[2] + 8, 4));
    fwrite(out, 1, sizeof(out), stdout);

    lines[0] = 8;
    assert(av_image_copy_to_buffer((uint8_t *)lines, 12, src, lines,
                                   AV_PIX_FMT_GRAY8, 4, 3, 1) == 12);
    assert(lines[0] == 16);
    assert(!memcmp((uint8_t *)lines + 4, in[0] + 16, 4));
    assert(!memcmp((uint8_t *)lines + 8, in[0] + 32, 4));
    fwrite(lines, 1, 12, stdout);

    /* Painting can change either sign of stride on the first or a later row. */
    for (int direction = -1; direction <= 1; direction += 2) {
        for (int overwritten = 0; overwritten < 3; overwritten++) {
            ptrdiff_t arena[24], *stride = arena + 12;
            memset(arena, 0xa5, sizeof(arena));
            stride[0] = direction * 2 * (ptrdiff_t)sizeof(*stride);
            uint8_t *first = (uint8_t *)arena + 12 * sizeof(*stride);
            uint8_t *planes[4] = {first - overwritten * stride[0]};
            const uint32_t black[4] = {0};
            assert(av_image_fill_color(planes, stride, AV_PIX_FMT_GRAY8, black, sizeof(*stride), 4, 0) == 0);
            assert(stride[0] == 0);
            fwrite(arena, 1, sizeof(arena), stdout);
        }
    }
}

static void formats(void)
{
    const AVPixFmtDescriptor *desc = NULL;
    unsigned formats = 0, images = 0;
    while ((desc = av_pix_fmt_desc_next(desc))) {
        enum AVPixelFormat fmt = av_pix_fmt_desc_get_id(desc);
        uint32_t color[4] = {0};
        for (unsigned c = 0; c < desc->nb_components; c++) {
            unsigned depth = desc->comp[c].depth;
            uint32_t value = 0x8f3b6a71U >> c;
            color[c] = depth >= 32 ? value : value & ((UINT32_C(1) << depth) - 1);
        }
        formats++;
        number(fmt);
        number(av_image_fill_color(NULL, NULL, fmt, color, 11, 7, 0));
        number(av_image_fill_black(NULL, NULL, fmt, AVCOL_RANGE_MPEG, 11, 7));
        for (int align = 1; align <= 16; align *= 4) {
            const int w = 11, h = 7;
            int size = av_image_get_buffer_size(fmt, w, h, align);
            number(size);
            if (size <= 0) continue;
            uint8_t *a = av_malloc(size + 128), *b = av_malloc(size + 128), *flat = av_malloc(size + 128);
            uint8_t *src[4], *dst[4];
            int sp[4], dp[4];
            assert(a && b && flat);
            assert(av_image_fill_arrays(src, sp, a, fmt, w, h, align) == size);
            assert(av_image_fill_arrays(dst, dp, b, fmt, w, h, align) == size);
            ptrdiff_t wide[4] = {sp[0], sp[1], sp[2], sp[3]};
            for (int i = 0; i < size + 128; i++) a[i] = (uint8_t)(i * 13 + i / 11 + fmt);
            memset(b, 0xa3, size + 128);
            av_image_copy(dst, dp, (const uint8_t *const *)src, sp, fmt, w, h);
            fwrite(b, 1, size + 128, stdout);
            /* Exercise signed strides without moving the separately stored palette. */
            const uint8_t *reversed[4] = {0};
            ptrdiff_t rp[4] = {0}, wp[4] = {0};
            for (int plane = 0; plane < 4; plane++) {
                reversed[plane] = src[plane];
                rp[plane] = sp[plane];
                wp[plane] = dp[plane];
                if (!src[plane] || ((desc->flags & AV_PIX_FMT_FLAG_PAL) && plane == 1))
                    continue;
                int shift = plane == 1 || plane == 2 ? desc->log2_chroma_h : 0;
                int rows = (h + (1 << shift) - 1) >> shift;
                reversed[plane] += (rows - 1) * sp[plane];
                rp[plane] = -sp[plane];
            }
            memset(b, 0x9a, size + 128);
            av_image_copy_uc_from(dst, wp, reversed, rp, fmt, w, h);
            fwrite(b, 1, size + 128, stdout);
            memset(flat, 0x51, size + 128);
            number(av_image_copy_to_buffer(flat, size - 1, (const uint8_t *const *)dst, dp, fmt, w, h, align));
            assert(flat[0] == 0x51);
            number(av_image_copy_to_buffer(flat, size, (const uint8_t *const *)dst, dp, fmt, w, h, align));
            fwrite(flat, 1, size + 128, stdout);
            number(av_image_fill_color(src, wide, fmt, color, w, h, 0));
            fwrite(a, 1, size + 128, stdout);
            number(av_image_fill_black(src, wide, fmt, AVCOL_RANGE_JPEG, w, h));
            fwrite(a, 1, size + 128, stdout);
            av_free(a); av_free(b); av_free(flat);
            images++;
        }
    }
    fprintf(stderr, "%u registered pixel descriptors and %u image layouts\n", formats, images);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    transfer_planes();
    stride_storage();
    formats();
    return ferror(stdout);
}
