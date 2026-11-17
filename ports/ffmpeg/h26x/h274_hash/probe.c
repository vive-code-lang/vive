/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/h274.h"
#include "libavutil/common.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static const enum AVPixelFormat formats[] = {
    AV_PIX_FMT_GRAY8, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P10,
    AV_PIX_FMT_YUV444P12, AV_PIX_FMT_GRAY16, AV_PIX_FMT_NONE,
};

int main(void)
{
    H274HashContext *ctx = NULL;
    char op, digits[97];
    int kind, format, w, h, sign, nulls, limit;
    while (scanf(" %c %d %d %d %d %d %d %d %96s", &op, &kind, &format, &w, &h,
                 &sign, &nulls, &limit, digits) == 9) {
        AVFrame frame = {.width=w, .height=h, .format=formats[format]};
        H274SEIPictureHash expected = {.hash_type=kind, .present=1};
        const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(frame.format);
        uint8_t *backing[3] = {0};
        int ret = 0;
        if (op == 'V') {
            for (int c = 0; d && c < d->nb_components; c++) {
                int rows = c ? h >> d->log2_chroma_h : h;
                int width = c ? w >> d->log2_chroma_w : w;
                int depth = d->comp[c].depth, step = d->comp[c].step;
                int physical = (width + 4) * step + 8;
                backing[c] = av_malloc(physical * (rows + 1));
                if (!backing[c]) return 2;
                memset(backing[c], 0xa5, physical * (rows + 1));
                frame.linesize[c] = sign & (1 << c) ? -physical : physical;
                frame.data[c] = backing[c] + ((rows && frame.linesize[c] < 0) ? (rows - 1) * physical : 0);
                for (int y = 0; y < rows; y++) {
                    uint8_t *row = frame.data[c] + (ptrdiff_t)y * frame.linesize[c];
                    for (int x = 0; x < width; x++) {
                        unsigned val = (x * 7103u + y * 137u + c * 1201u + 97u) & ((1u << depth) - 1);
                        if (step == 1) row[x] = val;
                        else AV_WN16(row + x * step, val);
                    }
                }
            }
            if (kind >= 0 && kind <= 2) {
                unsigned char bytes[48];
                for (int i = 0; i < 48; i++) { unsigned value;
                    if (sscanf(digits + 2 * i, "%2x", &value) != 1) return 2;
                    bytes[i] = value;
                }
                for (int c = 0; c < 3; c++) {
                    if (!kind) memcpy(expected.md5[c], bytes + 16 * c, 16);
                    else if (kind == 1) expected.crc[c] = AV_RB16(bytes + 16 * c);
                    else memcpy(&expected.checksum[c], bytes + 16 * c, 4);
                }
            }
        }
        if (limit >= 0) av_max_alloc(limit);
        switch (op) {
        case 'I': ret = ff_h274_hash_init(nulls & 1 ? NULL : &ctx, kind); break;
        case 'V': ret = ff_h274_hash_verify(nulls & 1 ? NULL : ctx, nulls & 2 ? NULL : &expected,
                                            nulls & 4 ? NULL : &frame, w, h); break;
        case 'F': ff_h274_hash_freep(&ctx); break;
        default: return 2;
        }
        av_max_alloc(INT_MAX);
        printf("%c %d %d\n", op, ret, !!ctx);
        for (int c = 0; c < 3; c++) av_free(backing[c]);
    }
    ff_h274_hash_freep(&ctx);
    return ferror(stdin) || ferror(stdout);
}
