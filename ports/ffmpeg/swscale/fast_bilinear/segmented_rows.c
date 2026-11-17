/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/buffer.h"
#include "libavutil/frame.h"
#include "libswscale/swscale_internal.h"

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    int in = atoi(argv[1]), out = atoi(argv[2]), padding = atoi(argv[3]);
    int backed = atoi(argv[4]), oracle = atoi(argv[5]);
    SwsContext *ctx = sws_getContext(in, 1, AV_PIX_FMT_YUV444P, out, 1, AV_PIX_FMT_YUV444P,
                                     SWS_FAST_BILINEAR, NULL, NULL, NULL);
    if (!ctx) return 3;
    SwsInternal *c = sws_internal(ctx);
    if (!c->canMMXEXTBeUsed || !c->hyscale_fast || !c->hcscale_fast) return 4;
#if CONFIG_LIBVIVE_SWSCALE_FAST_BILINEAR && HAVE_MMXEXT_INLINE
    if (c->hyscale_fast != ff_vive_sws_segmented_luma ||
        c->hcscale_fast != ff_vive_sws_segmented_chroma ||
        c->lumMmxextFilterCode || c->chrMmxextFilterCode) return 5;
#endif
    AVFrame *src = av_frame_alloc(), *dst = av_frame_alloc();
    if (!src || !dst) return 6;
    src->format = dst->format = AV_PIX_FMT_YUV444P;
    src->width = in; dst->width = out; src->height = dst->height = 1;
    if (av_frame_get_buffer(dst, 32) < 0) return 6;
    int16_t *rows[3];
    for (int p = 0; p < 3; p++) {
        /* Keep the stock oracle's physical read window legal. The AVBufferRef
         * independently describes the caller's supplied view. */
        src->buf[p] = av_buffer_alloc(in + 1024);
        rows[p] = av_malloc_array(out, sizeof(*rows[p]));
        if (!src->buf[p] || !rows[p]) return 6;
        src->data[p] = src->buf[p]->data;
        src->linesize[p] = in + 1024;
        for (int x = 0; x < in + 1024; x++)
            src->data[p][x] = x < in ? x * 41 + 11 + (x >> 7) + 19 * p : x * 61 + 93 + 37 * p;
        int known = backed ? padding : 16;
        if (oracle)
            memset(src->data[p] + in + known, src->data[p][in + known - 1], 1024 - known);
        src->buf[p]->size = in + padding;
    }
    if (backed && sws_frame_start(ctx, dst, src) < 0) return 7;
    c->hyscale_fast(c, rows[0], out, src->data[0], in, c->lumXInc);
    c->hcscale_fast(c, rows[1], rows[2], c->chrDstW, src->data[1], src->data[2], c->chrSrcW, c->chrXInc);
    for (int p = 0; p < 3; p++) {
        fwrite(rows[p], sizeof(*rows[p]), p ? c->chrDstW : out, stdout);
        av_free(rows[p]);
    }
    if (backed) sws_frame_end(ctx);
    av_frame_free(&dst);
    av_frame_free(&src);
    sws_freeContext(ctx);
    return 0;
}
