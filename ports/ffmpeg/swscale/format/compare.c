/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/frame.h"
#include "libavutil/pixdesc.h"
#include "libswscale/ops.h"
#include "libswscale/swscale.h"

static void ratio(AVRational q)
{
    printf(" %d/%d", q.num, q.den);
}

#if CONFIG_UNSTABLE
static void program(SwsOpList **ptr, int rc, bool incomplete)
{
    const SwsOpList *list = *ptr;
    printf(" => %d %d %d", rc, incomplete, list->num_ops);
    for (int c = 0; c < 4; c++) {
        printf(" %u", list->comps_src.flags[c]);
        ratio(list->comps_src.min[c]); ratio(list->comps_src.max[c]);
    }
    for (int i = 0; i < list->num_ops; i++) {
        const SwsOp *op = &list->ops[i];
        printf(" |%d.%d", op->op, op->type);
        switch (op->op) {
        case SWS_OP_READ: case SWS_OP_WRITE:
            printf(" %d %d %d", op->rw.elems, op->rw.packed, op->rw.frac); break;
        case SWS_OP_UNPACK: case SWS_OP_PACK:
            for (int j = 0; j < 4; j++) printf(" %d", op->pack.pattern[j]);
            break;
        case SWS_OP_SWIZZLE:
            for (int j = 0; j < 4; j++) printf(" %d", op->swizzle.in[j]);
            break;
        case SWS_OP_CLEAR: case SWS_OP_MIN: case SWS_OP_MAX:
            for (int j = 0; j < 4; j++) ratio(op->c.q4[j]);
            break;
        case SWS_OP_CONVERT: printf(" %d", op->convert.to); break;
        case SWS_OP_RSHIFT: case SWS_OP_LSHIFT: printf(" %u", op->c.u); break;
        case SWS_OP_LINEAR:
            printf(" %x", op->lin.mask);
            for (int y = 0; y < 4; y++)
                for (int x = 0; x < 5; x++) ratio(op->lin.m[y][x]);
            break;
        case SWS_OP_DITHER:
            printf(" %d", op->dither.size_log2);
            for (int j = 0; j < 4; j++) printf(" %d", op->dither.y_offset[j]);
            for (int j = 0; j < 1 << (2 * op->dither.size_log2); j++) ratio(op->dither.matrix[j]);
            break;
        default: break;
        }
    }
    putchar('\n');
    ff_sws_op_list_free(ptr);
}

static void pixel(enum AVPixelFormat fmt, int encode)
{
    SwsOpList *p = ff_sws_op_list_alloc();
    int rc = encode ? ff_sws_encode_pixfmt(p, fmt) : ff_sws_decode_pixfmt(p, fmt);
    printf("pixel %d %d", fmt, encode);
    program(&p, rc, false);
}

static void color(SwsContext *ctx, enum AVPixelFormat fmt, int csp, int range,
                  int trc, int dither, int accurate, int gray)
{
    AVFrame frame = { .format = fmt, .width = 41, .height = 23 };
    SwsFormat dst = ff_fmt_from_frame(&frame, 0);
    frame.format = gray ? AV_PIX_FMT_GRAY8 : AV_PIX_FMT_RGB24;
    SwsFormat src = ff_fmt_from_frame(&frame, 0);
    dst.csp = csp; dst.range = range; dst.color.trc = trc;
    ctx->dither = dither;
    ctx->flags = accurate ? SWS_ACCURATE_RND : 0;
    for (int encode = 0; encode < 2; encode++) {
        SwsOpList *p = ff_sws_op_list_alloc();
        bool incomplete = false;
        int rc = encode ? ff_sws_encode_colors(ctx, SWS_PIXEL_F32, p, &src, &dst, &incomplete) :
                          ff_sws_decode_colors(ctx, SWS_PIXEL_F32, p, &dst, &incomplete);
        printf("color %d %d %d %d %d %d %d %d", fmt, encode, csp, range, trc, dither, accurate, gray);
        program(&p, rc, incomplete);
    }
}

#endif

#include "frame_cases.h"

int main(void)
{
    frame_cases();
#if CONFIG_UNSTABLE
    const AVPixFmtDescriptor *d = NULL;
    SwsContext *ctx = sws_alloc_context();
    pixel(AV_PIX_FMT_NONE, 0); pixel(AV_PIX_FMT_NONE, 1);
    while ((d = av_pix_fmt_desc_next(d))) {
        enum AVPixelFormat fmt = av_pix_fmt_desc_get_id(d);
        pixel(fmt, 0); pixel(fmt, 1);
        color(ctx, fmt, d->flags & AV_PIX_FMT_FLAG_RGB ? AVCOL_SPC_RGB : AVCOL_SPC_BT709,
              AVCOL_RANGE_JPEG, AVCOL_TRC_BT709, SWS_DITHER_NONE, 1, 0);
    }

    const enum AVPixelFormat samples[] = { AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUVA444P10BE,
        AV_PIX_FMT_GRAY16LE, AV_PIX_FMT_GRAYF32LE, AV_PIX_FMT_YA8, AV_PIX_FMT_GBRAP12LE,
        AV_PIX_FMT_XYZ12BE, AV_PIX_FMT_MONOWHITE };
    for (unsigned i = 0; i < sizeof(samples) / sizeof(samples[0]); i++) {
        for (int space = 0; space < AVCOL_SPC_NB; space++)
            for (int range = 0; range < AVCOL_RANGE_NB; range++)
                color(ctx, samples[i], space, range, AVCOL_TRC_BT709, SWS_DITHER_NONE, 0, 0);
        for (int dither = 0; dither < SWS_DITHER_NB; dither++)
            for (int j = 0; j < 4; j++)
                color(ctx, samples[i], AVCOL_SPC_BT2020_NCL, AVCOL_RANGE_JPEG,
                      j & 1 ? AVCOL_TRC_SMPTEST2084 : AVCOL_TRC_BT709, dither, j & 1, j >> 1);
    }
    sws_free_context(&ctx);
#endif
    return ferror(stdout);
}
