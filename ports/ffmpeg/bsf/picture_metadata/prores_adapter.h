/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_picture_metadata.h>

static int prores_metadata_init(AVBSFContext *bsf)
{
    ProresMetadataContext *s = bsf->priv_data;
    uint64_t problem;
    if (!vive_prores_options(s->color_primaries, s->matrix_coefficients, &problem))
        return AVERROR(EINVAL);
    if (problem == 1)
        av_log(bsf, AV_LOG_ERROR, "Color primaries %d is not a valid value\n", s->color_primaries);
    if (problem == 2)
        av_log(bsf, AV_LOG_ERROR, "Colorspace %d is not a valid value\n", s->matrix_coefficients);
    return problem ? AVERROR(EINVAL) : 0;
}

bool ff_vive_pic_edit_colors(uint64_t context, uint64_t handle)
{
    static const char *const errors[] = { NULL, "not enough data in prores frame\n",
                                          "invalid frame header\n", "invalid frame header size\n" };
    AVBSFContext *ctx = (AVBSFContext *)(uintptr_t)context;
    AVPacket *p = (AVPacket *)(uintptr_t)handle;
    ProresMetadataContext *s = ctx->priv_data;
    uint64_t problem;
    if (!vive_prores_edit(p->data, p->size, s->color_primaries, s->transfer_characteristics,
                          s->matrix_coefficients, &problem))
        return false;
    if (problem)
        av_log(ctx, AV_LOG_ERROR, "%s", errors[problem]);
    return !problem;
}

static int prores_metadata(AVBSFContext *ctx, AVPacket *p)
{
    uint64_t error;
    return vive_prores_packet((uintptr_t)ctx, (uintptr_t)p, &error)
           ? -(int)error : AVERROR_INVALIDDATA;
}
