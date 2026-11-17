/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int fmt_color_ops(SwsContext *ctx, SwsPixelType type, SwsOpList *ops,
                         const SwsFormat *src, const SwsFormat *fmt, bool *incomplete, bool encode)
{
    const SwsPixelType pixel = fmt_pixel_type(fmt->format);
    const AVPixFmtDescriptor *d = fmt->desc;
    if (!pixel)
        return AVERROR(ENOTSUP);

    const unsigned flags = !!(d->flags & AV_PIX_FMT_FLAG_FLOAT) |
                           !!(d->flags & AV_PIX_FMT_FLAG_XYZ) << 1 |
                           !!(d->flags & AV_PIX_FMT_FLAG_ALPHA) << 2;
    uint64_t depths = 0, program, noise_size, offsets, bounds;
    for (int c = 0; c < 4; c++)
        depths |= (uint64_t)d->comp[c].depth << (8 * c);
    av_assert0(vive_sws_fmt_colors(encode, fmt->csp, fmt->range, flags, d->nb_components,
                                   depths, src->desc->nb_components, fmt->color.trc, ctx->dither,
                                   ctx->flags & SWS_ACCURATE_RND, &program, &noise_size, &offsets, &bounds));

    while (program) {
        SwsOp op = { .type = type };
        unsigned stage = program & 15;
        program >>= 4;
        switch (stage) {
        case 1:
            op.type = pixel;
            op.op = SWS_OP_CONVERT;
            op.convert.to = type;
            break;
        case 2:
            op.op = SWS_OP_LINEAR;
            av_assert0(vive_sws_fmt_range((uint8_t *)op.lin.m, sizeof(op.lin.m), HAVE_BIGENDIAN,
                                          encode, fmt->format, fmt->csp, fmt->range,
                                          flags, d->nb_components, depths));
            op.lin.mask = ff_sws_linear_mask(op.lin);
            break;
        case 3: {
            const enum AVColorSpace space = fmt->csp == AVCOL_SPC_UNSPECIFIED ? AVCOL_SPC_BT470BG : fmt->csp;
            const AVLumaCoefficients *luma = av_csp_luma_coeffs_from_avcsp(space);
            op.op = SWS_OP_LINEAR;
            av_assert0(vive_sws_fmt_matrix((uint8_t *)op.lin.m, sizeof(op.lin.m), HAVE_BIGENDIAN,
                                            encode, space, luma ? fmt_ratio(luma->cr) : 0,
                                            luma ? fmt_ratio(luma->cg) : 0, luma ? fmt_ratio(luma->cb) : 0));
            op.lin.mask = ff_sws_linear_mask(op.lin);
            break;
        }
        case 4:
            *incomplete = true;
            continue;
        case 5: {
            size_t bytes = sizeof(AVRational) << (2 * noise_size);
            op.op = SWS_OP_DITHER;
            op.dither.size_log2 = noise_size;
            op.dither.matrix = av_refstruct_allocz(bytes);
            if (!op.dither.matrix)
                return AVERROR(ENOMEM);
            av_assert0(vive_sws_fmt_bayer((uint8_t *)op.dither.matrix, bytes, noise_size, HAVE_BIGENDIAN));
            for (int c = 0; c < 4; c++)
                op.dither.y_offset[c] = (offsets >> (4 * c)) & 15;
            break;
        }
        case 6:
            op.op = SWS_OP_MAX;
            for (int c = 0; c < 4; c++)
                op.c.q4[c] = Q0;
            break;
        case 7:
            op.op = SWS_OP_MIN;
            for (int c = 0; c < 4; c++) {
                unsigned depth = (bounds >> (8 * c)) & 255;
                if (depth) op.c.q4[c] = Q((1U << depth) - 1);
            }
            break;
        case 8:
            op.op = SWS_OP_CONVERT;
            op.convert.to = pixel;
            break;
        case 9: return AVERROR(ENOTSUP);
        case 10: return AVERROR(EINVAL);
        default: av_unreachable("Invalid format operation");
        }
        RET(ff_sws_op_list_append(ops, &op));
    }
    return 0;
}

int ff_sws_decode_colors(SwsContext *ctx, SwsPixelType type,
                         SwsOpList *ops, const SwsFormat *fmt, bool *incomplete)
{
    return fmt_color_ops(ctx, type, ops, fmt, fmt, incomplete, false);
}

int ff_sws_encode_colors(SwsContext *ctx, SwsPixelType type, SwsOpList *ops,
                         const SwsFormat *src, const SwsFormat *dst, bool *incomplete)
{
    return fmt_color_ops(ctx, type, ops, src, dst, incomplete, true);
}
