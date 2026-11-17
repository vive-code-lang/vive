/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "buffers_api.h"

typedef struct VfbSideCall {
    BufferSourceContext *source;
    const AVBufferSrcParameters *input;
    AVFrameSideData **data;
    int count;
} VfbSideCall;

bool vfb_take_hw(uint64_t h, uint64_t *raw)
{
    BufferSourceContext *s = vfb_ctx(h)->priv;
    *raw = (uintptr_t)s->hw_frames_ctx;
    s->hw_frames_ctx = NULL;
    return true;
}

bool vfb_ref_hw(uint64_t in, uint64_t *raw, uint64_t *why)
{
    *raw = (uintptr_t)av_buffer_ref((AVBufferRef *)(uintptr_t)in);
    return *raw || vfb_result(AVERROR(ENOMEM), why);
}

bool vfb_park_hw(uint64_t h, uint64_t raw)
{
    BufferSourceContext *s = vfb_ctx(h)->priv;
    s->hw_frames_ctx = (AVBufferRef *)(uintptr_t)raw;
    return true;
}

bool vfb_unref_hw(uint64_t raw)
{
    AVBufferRef *ref = (AVBufferRef *)(uintptr_t)raw;
    av_buffer_unref(&ref);
    return true;
}

bool vfb_take_side(uint64_t h)
{
    VfbSideCall *c = (VfbSideCall *)(uintptr_t)h;
    c->data = c->source->side_data;
    c->count = c->source->nb_side_data;
    c->source->side_data = NULL;
    c->source->nb_side_data = 0;
    return true;
}

bool vfb_clone_side(uint64_t h, uint64_t i, uint64_t *why)
{
    VfbSideCall *c = (VfbSideCall *)(uintptr_t)h;
    return vfb_result(av_frame_side_data_clone(&c->data, &c->count, c->input->side_data[i], 0), why);
}

bool vfb_park_side(uint64_t h)
{
    VfbSideCall *c = (VfbSideCall *)(uintptr_t)h;
    c->source->side_data = c->data;
    c->source->nb_side_data = c->count;
    c->data = NULL;
    c->count = 0;
    return true;
}

bool vfb_free_side(uint64_t h)
{
    VfbSideCall *c = (VfbSideCall *)(uintptr_t)h;
    av_frame_side_data_free(&c->data, &c->count);
    return true;
}

static int vfb_set_hw(AVFilterContext *ctx, AVBufferRef *input)
{
    uint64_t status;
    return vive_buffer_source_hardware_ref((uintptr_t)ctx, (uintptr_t)input, &status)
         ? -(int64_t)status : AVERROR_BUG;
}

static int vfb_set_side(AVFilterContext *ctx, const AVBufferSrcParameters *param)
{
    VfbSideCall c = { .source = ctx->priv, .input = param };
    uint64_t status;
    unsigned count = param && param->nb_side_data > 0 ? param->nb_side_data : 0;
    return vive_buffer_source_side_data((uintptr_t)&c, count, !param, &status)
         ? -(int64_t)status : AVERROR_BUG;
}
