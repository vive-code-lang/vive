/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included from FFmpeg's vf_fieldorder.c after FieldOrderContext. */
#include <vive_fieldorder.h>
#define VIVE_PLANE_ROWS vive_fieldorder_rows_within
#include <vive_filter_planes.h>

bool ff_vive_field_writable(uint64_t raw, uint64_t *value)
{
    *value = av_frame_is_writable((AVFrame *)(uintptr_t)raw);
    return true;
}

bool ff_vive_field_alloc(uint64_t link, uint64_t raw, uint64_t *allocated)
{
    AVFilterLink *input = (AVFilterLink *)(uintptr_t)link;
    AVFilterLink *out = input->dst->outputs[0];
    AVFrame *frame = ff_get_video_buffer(out, out->w, out->h);
    if (!frame)
        return false;
    av_frame_copy_props(frame, (AVFrame *)(uintptr_t)raw);
    *allocated = (uintptr_t)frame;
    return true;
}

bool ff_vive_field_plane(uint64_t link, uint64_t source, uint64_t target, uint64_t index,
                         uint64_t height, uint64_t up, uint64_t *present)
{
    AVFilterLink *input = (AVFilterLink *)(uintptr_t)link;
    const FieldOrderContext *s = input->dst->priv;
    AVFrame *src = (AVFrame *)(uintptr_t)source, *dst = (AVFrame *)(uintptr_t)target;
    AVBufferRef *in, *out;
    uint64_t so, doff, done;
    *present = !!src->data[index] && src->linesize[index];
    if (!*present)
        return true;
    in = ff_vive_plane_owner(src, index, s->line_size[index], height, src->linesize[index]);
    if (!in)
        return false;
    so = src->data[index] - in->data;
    if (src == dst)
        return vive_fieldorder_move(in->data, in->size, so, src->linesize[index], s->line_size[index], height, up, &done);
    out = ff_vive_plane_owner(dst, index, s->line_size[index], height, dst->linesize[index]);
    if (!out)
        return false;
    doff = dst->data[index] - out->data;
    return vive_fieldorder_copy(in->data, in->size, out->data, out->size, so, src->linesize[index],
                                doff, dst->linesize[index], s->line_size[index], height, up, &done);
}

bool ff_vive_field_send(uint64_t link, uint64_t raw, uint64_t flags, uint64_t *status)
{
    AVFilterLink *input = (AVFilterLink *)(uintptr_t)link;
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    frame->flags = (int)flags;
    *status = (uint64_t)(int64_t)ff_filter_frame(input->dst->outputs[0], frame);
    return true;
}

bool ff_vive_field_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_field_log(uint64_t link, uint64_t reason)
{
    AVFilterLink *input = (AVFilterLink *)(uintptr_t)link;
    if (reason < 2)
        av_log(input->dst, AV_LOG_VERBOSE, "Skipping %s.\n",
               reason ? "frame with same field order" : "progressive frame");
    else
        av_log(input->dst, AV_LOG_TRACE, "picture will move %s one line\n", reason == 2 ? "up" : "down");
    return true;
}
