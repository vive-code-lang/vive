/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in libavfilter/vf_vflip.c after its original private context. */
#include <vive_vflip.h>
#define VIVE_PLANE_ROWS vive_vflip_rows_within
#include <vive_filter_planes.h>

bool ff_vive_vflip_alloc(uint64_t link, uint64_t w, uint64_t h, uint64_t source, uint64_t *output)
{
    AVFilterLink *input = (AVFilterLink *)(uintptr_t)link;
    AVFrame *frame = ff_get_video_buffer(input->dst->outputs[0], w, h);
    if (!frame)
        return false;
    if (source)
        av_frame_copy_props(frame, (AVFrame *)(uintptr_t)source);
    *output = (uintptr_t)frame;
    return true;
}

bool ff_vive_vflip_plane(uint64_t raw, uint64_t index, uint64_t height, uint64_t vsub)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    uint64_t low = 0, high = UINTPTR_MAX, origin, pitch;
    if (!frame->data[index])
        return true;
    AVBufferRef *buf = av_frame_get_plane_buffer(frame, index);
    if (buf) {
        low = (uintptr_t)buf->data;
        high = low + buf->size - 1;
    }
    if (!vive_vflip_view(index, height, vsub, (uintptr_t)frame->data[index], frame->linesize[index],
                         low, high, &origin, &pitch)) {
        buf = ff_vive_image_plane_owner(frame, index, frame->width, height);
        if (!buf || !vive_vflip_view(index, height, vsub, (uintptr_t)frame->data[index], frame->linesize[index],
                                     (uintptr_t)buf->data, (uintptr_t)buf->data + buf->size - 1, &origin, &pitch))
            return false;
    }
    frame->data[index] = (uint8_t *)(uintptr_t)origin;
    frame->linesize[index] = (int)(int64_t)pitch;
    return true;
}

bool ff_vive_vflip_bayer(uint64_t input, uint64_t output, uint64_t bytes, uint64_t height)
{
    AVFrame *src = (AVFrame *)(uintptr_t)input, *dst = (AVFrame *)(uintptr_t)output;
    AVBufferRef *in = ff_vive_plane_owner(src, 0, bytes, height, src->linesize[0]);
    AVBufferRef *out = ff_vive_plane_owner(dst, 0, bytes, height, dst->linesize[0]);
    uint64_t rows;
    if (!in || !out)
        return false;
    return vive_vflip_bayer(in->data, in->size, out->data, out->size, src->data[0] - in->data, src->linesize[0],
                            dst->data[0] - out->data, dst->linesize[0], bytes, height, &rows);
}

bool ff_vive_vflip_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_vflip_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    AVFilterLink *input = (AVFilterLink *)(uintptr_t)link;
    *status = (uint64_t)(int64_t)ff_filter_frame(input->dst->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

bool ff_vive_vflip_log_odd(uint64_t link)
{
    AVFilterLink *input = (AVFilterLink *)(uintptr_t)link;
    av_log(input->dst, AV_LOG_ERROR, "Bayer vertical flip needs even height\n");
    return true;
}

static int config_input(AVFilterLink *link)
{
    FlipContext *flip = link->dst->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(link->format);
    uint64_t kind;
    if (!vive_vflip_kind(desc->flags, AV_PIX_FMT_FLAG_BAYER, desc->comp[0].step, &kind))
        return AVERROR_BUG;
    flip->vsub = desc->log2_chroma_h;
    flip->bayer = kind;
    return 0;
}

static AVFrame *get_video_buffer(AVFilterLink *link, int w, int h)
{
    const FlipContext *flip = link->dst->priv;
    uint64_t output;
    return vive_vflip_buffer((uintptr_t)link, w, h, flip->vsub, &output) ? (AVFrame *)(uintptr_t)output : NULL;
}

static int filter_frame(AVFilterLink *link, AVFrame *frame)
{
    const FlipContext *flip = link->dst->priv;
    const AVFilterLink *out = link->dst->outputs[0];
    uint64_t status;
    return vive_vflip_frame((uintptr_t)link, (uintptr_t)frame, link->h, out->w, out->h, flip->vsub, flip->bayer,
                            (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_BUG;
}
