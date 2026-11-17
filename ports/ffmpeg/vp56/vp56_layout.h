/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP56, Copyright (C) 2006 Aurelien Jacobs <aurel@gnuage.org>. */

bool ff_vp56_resize_shape(uint64_t context, uint64_t *width, uint64_t *height, uint64_t *flip,
                          uint64_t *line0, uint64_t *line1, uint64_t *line2, uint64_t *line3)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    const AVFrame *frame = s->frames[VP56_FRAME_CURRENT];
    *width = s->avctx->coded_width;
    *height = s->avctx->coded_height;
    *flip = s->flip;
    *line0 = frame->linesize[0];
    *line1 = frame->linesize[1];
    *line2 = frame->linesize[2];
    *line3 = frame->linesize[3];
    return true;
}

bool ff_vp56_resize_store(uint64_t context, uint64_t width, uint64_t height,
                          uint64_t half_width, uint64_t half_height, uint64_t mb_width,
                          uint64_t mb_height, uint64_t line0, uint64_t line1,
                          uint64_t line2, uint64_t line3)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;

    s->plane_width[0] = s->plane_width[3] = width;
    s->plane_width[1] = s->plane_width[2] = half_width;
    s->plane_height[0] = s->plane_height[3] = height;
    s->plane_height[1] = s->plane_height[2] = half_height;
    s->have_undamaged_frame = 0;
    s->stride[0] = (int32_t)line0;
    s->stride[1] = (int32_t)line1;
    s->stride[2] = (int32_t)line2;
    s->stride[3] = (int32_t)line3;
    s->mb_width = mb_width;
    s->mb_height = mb_height;
    return true;
}

bool ff_vp56_resize_reject(uint64_t context)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    ff_set_dimensions(s->avctx, 0, 0);
    av_log(s->avctx, AV_LOG_ERROR, "picture too big\n");
    return true;
}

bool ff_vp56_resize_above(uint64_t context, uint64_t count)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    av_reallocp_array(&s->above_blocks, count, sizeof(*s->above_blocks));
    return true;
}

bool ff_vp56_resize_macroblocks(uint64_t context, uint64_t count)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    av_reallocp_array(&s->macroblocks, count, sizeof(*s->macroblocks));
    return true;
}

bool ff_vp56_resize_edge(uint64_t context, uint64_t bytes)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    av_free(s->edge_emu_buffer_alloc);
    s->edge_emu_buffer_alloc = av_malloc(bytes);
    s->edge_emu_buffer = s->edge_emu_buffer_alloc;
    return true;
}

bool ff_vp56_resize_slots(uint64_t context, uint64_t *above, uint64_t *macroblocks,
                          uint64_t *edge, uint64_t *alpha)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *above = (uintptr_t)s->above_blocks;
    *macroblocks = (uintptr_t)s->macroblocks;
    *edge = (uintptr_t)s->edge_emu_buffer_alloc;
    *alpha = (uintptr_t)s->alpha_context;
    return true;
}

bool ff_vp56_resize_offset(uint64_t context, uint64_t distance)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    s->edge_emu_buffer += (int64_t)distance;
    return true;
}

bool ff_vp56_picture_stage(uint64_t context, uint64_t *status)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *status = (int64_t)av_frame_replace(s->frames[VP56_FRAME_PENDING],
                                       s->frames[VP56_FRAME_CURRENT]);
    return true;
}

bool ff_vp56_picture_pending(uint64_t context, uint64_t *pending)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *pending = !!s->frames[VP56_FRAME_PENDING]->buf[0];
    return true;
}

bool ff_vp56_picture_unref(uint64_t context, uint64_t slot)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    av_frame_unref(s->frames[slot]);
    return true;
}

bool ff_vp56_picture_swap(uint64_t context, uint64_t first, uint64_t second)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    FFSWAP(AVFrame *, s->frames[first], s->frames[second]);
    return true;
}

bool ff_vp56_descriptor_slot(uint64_t context, uint64_t index, uint64_t *slot)
{
    VP56Context *s = (VP56Context *)(uintptr_t)context;
    *slot = (uintptr_t)&s->frames[index];
    return true;
}

bool ff_vp56_descriptor_new(uint64_t *descriptor)
{
    AVFrame *frame = av_frame_alloc();
    if (!frame)
        return false;
    *descriptor = (uintptr_t)frame;
    return true;
}

bool ff_vp56_descriptor_store(uint64_t slot, uint64_t descriptor)
{
    *(AVFrame **)(uintptr_t)slot = (AVFrame *)(uintptr_t)descriptor;
    return true;
}

bool ff_vp56_descriptor_free(uint64_t slot)
{
    av_frame_free((AVFrame **)(uintptr_t)slot);
    return true;
}

bool ff_vp56_read_prob(uint64_t context, uint64_t probability, uint64_t *bit)
{
    VP56Context *s = (void *)(uintptr_t)context;
    *bit = vpx_rac_get_prob_branchy(&s->c, probability);
    return true;
}
