/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_format.h>

static SwsPixelType fmt_pixel_type(enum AVPixelFormat format)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(format);
    uint64_t type;
    av_assert0(vive_sws_fmt_pixel_type(d->comp[0].depth, d->flags & AV_PIX_FMT_FLAG_FLOAT, &type));
    return type;
}

static int fmt_pixel_ops(SwsOpList *list, enum AVPixelFormat format, bool encode)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(format);
    uint8_t desc[4][5] = {0};
    uint64_t rw, swizzle, pack, shift, clear, facts, ranges, program, pixel, raw;
    if (!d)
        return AVERROR(EINVAL);
    for (int c = 0; c < d->nb_components; c++) {
        const AVComponentDescriptor s = d->comp[c];
        desc[c][0] = s.plane;
        desc[c][1] = 128 + s.offset;
        desc[c][2] = s.step;
        desc[c][3] = s.shift;
        desc[c][4] = s.depth;
    }
    const bool planar = d->flags & AV_PIX_FMT_FLAG_PLANAR;
    const unsigned flags = !!(d->flags & AV_PIX_FMT_FLAG_FLOAT) | planar << 1 |
        !!(d->flags & (AV_PIX_FMT_FLAG_PAL | AV_PIX_FMT_FLAG_BAYER | AV_PIX_FMT_FLAG_BITSTREAM)) << 2 |
        (!!(d->flags & AV_PIX_FMT_FLAG_BE) != HAVE_BIGENDIAN) << 4 |
        !!(d->flags & AV_PIX_FMT_FLAG_ALPHA) << 5;
    if (!vive_sws_fmt_pixels(&desc[0][0], sizeof(desc), format, d->nb_components, flags,
                             d->log2_chroma_w | d->log2_chroma_h,
                             planar ? av_pix_fmt_count_planes(format) : d->nb_components,
                             encode, &rw, &swizzle, &pack, &shift, &clear, &facts,
                             &ranges, &program, &pixel, &raw))
        return AVERROR(ENOTSUP);

    if (!encode) {
        for (int c = 0; c < (rw & 7); c++)
            list->comps_src.flags[c] = facts;
        for (int c = 0; c < 4; c++) {
            const unsigned bits = (ranges >> (8 * c)) & 255;
            if (bits) {
                list->comps_src.min[c] = Q0;
                if (bits < 32)
                    list->comps_src.max[c] = Q((1U << bits) - 1);
            }
        }
    }

    while (program) {
        SwsOp op = { .op = program & 15, .type = (program >> 4) & 15 };
        switch (op.op) {
        case SWS_OP_READ:
        case SWS_OP_WRITE:
            op.rw = (SwsReadWriteOp){ .elems = rw & 7, .frac = (rw >> 3) & 3, .packed = rw >> 5 };
            break;
        case SWS_OP_SWIZZLE:
            for (int c = 0; c < 4; c++)
                op.swizzle.in[c] = (swizzle >> (4 * c)) & 15;
            break;
        case SWS_OP_UNPACK:
        case SWS_OP_PACK:
            for (int c = 0; c < 4; c++)
                op.pack.pattern[c] = (pack >> (4 * c)) & 15;
            break;
        case SWS_OP_LSHIFT:
        case SWS_OP_RSHIFT:
            op.c.u = shift;
            break;
        case SWS_OP_CLEAR:
            for (int c = 0; c < 4; c++)
                if (clear & (1U << c))
                    op.c.q4[c] = Q0;
            break;
        case SWS_OP_CONVERT:
            op.convert.to = encode ? raw : pixel;
            break;
        default: break;
        }
        RET(ff_sws_op_list_append(list, &op));
        program >>= 8;
    }
    return 0;
}

int ff_sws_decode_pixfmt(SwsOpList *ops, enum AVPixelFormat fmt)
{
    return fmt_pixel_ops(ops, fmt, false);
}

int ff_sws_encode_pixfmt(SwsOpList *ops, enum AVPixelFormat fmt)
{
    return fmt_pixel_ops(ops, fmt, true);
}
