/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_picture_metadata.h>

bool ff_vive_pic_texture(uint64_t context, uint64_t handle, uint64_t *offset, uint64_t *length)
{
    AVBSFContext *ctx = (AVBSFContext *)(uintptr_t)context;
    AVPacket *p = (AVPacket *)(uintptr_t)handle;
    HapqaExtractContext *s = ctx->priv_data;
    uint64_t problem;
    if (!vive_hapqa_texture(p->data, p->size, s->texture, offset, length, &problem))
        return false;
    if (problem == 17)
        av_log(ctx, AV_LOG_ERROR, "No valid texture found.\n");
    else if (problem)
        av_log(ctx, AV_LOG_ERROR, "Invalid section type for HAPQA %#04x.\n", (unsigned)problem - 1);
    return !problem;
}

static int hapqa_extract(AVBSFContext *ctx, AVPacket *p)
{
    uint64_t error;
    return vive_hapqa_packet((uintptr_t)ctx, (uintptr_t)p, &error)
           ? -(int)error : AVERROR_INVALIDDATA;
}
