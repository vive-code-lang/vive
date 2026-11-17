/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in the original FFmpeg software copy registration. */
#include <vive_video_copy.h>
#include "libavutil/imgutils.h"

typedef struct CopyFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} CopyFormats;

typedef struct CopyJob {
    AVFilterLink *out;
    int bytes[4];
    size_t rows[4];
} CopyJob;

bool ff_vive_vcopy_formats(uint64_t job, uint64_t required, uint64_t rejected, uint64_t *code)
{
    CopyFormats *f = (CopyFormats *)(uintptr_t)job;
    *code = (int64_t)ff_set_common_formats2(f->ctx, f->in, f->out, ff_formats_pixdesc_filter(required, rejected));
    return true;
}

bool ff_vive_vcopy_alloc(uint64_t job, uint64_t w, uint64_t h, uint64_t *raw)
{
    CopyJob *c = (CopyJob *)(uintptr_t)job;
    *raw = (uintptr_t)ff_get_video_buffer(c->out, w, h);
    return *raw != 0;
}

bool ff_vive_vcopy_props(uint64_t dst, uint64_t src, uint64_t *code)
{
    *code = (int64_t)av_frame_copy_props((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

bool ff_vive_vcopy_layout(uint64_t job, uint64_t src)
{
    CopyJob *c = (CopyJob *)(uintptr_t)job;
    const AVFrame *f = (const AVFrame *)(uintptr_t)src;
    const ptrdiff_t unit[4] = { 1, 1, 1, 1 };
    return av_image_fill_linesizes(c->bytes, f->format, f->width) >= 0 &&
           av_image_fill_plane_sizes(c->rows, f->format, f->height, unit) >= 0;
}

bool ff_vive_vcopy_view(uint64_t job, uint64_t raw, uint64_t index, uint64_t *offset, uint64_t *capacity,
                        uint64_t *bytes, uint64_t *rows, uint64_t *stride)
{
    CopyJob *c = (CopyJob *)(uintptr_t)job;
    const AVFrame *f = (const AVFrame *)(uintptr_t)raw;
    AVBufferRef *owner = av_frame_get_plane_buffer(f, index);
    *offset = owner ? (uintptr_t)f->data[index] - (uintptr_t)owner->data : 0;
    *capacity = owner ? owner->size : 0;
    *bytes = c->bytes[index];
    *rows = c->rows[index];
    *stride = (int64_t)f->linesize[index];
    return true;
}

bool ff_vive_vcopy_candidate(uint64_t raw, uint64_t index, uint64_t slot, uint64_t *offset, uint64_t *capacity)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)raw;
    AVBufferRef *owner;
    if (slot < AV_NUM_DATA_POINTERS)
        owner = f->buf[slot];
    else if (slot - AV_NUM_DATA_POINTERS < (unsigned)f->nb_extended_buf)
        owner = f->extended_buf[slot - AV_NUM_DATA_POINTERS];
    else
        return false;
    *offset = owner ? (uintptr_t)f->data[index] - (uintptr_t)owner->data : 0;
    *capacity = owner ? owner->size : 0;
    return true;
}

bool ff_vive_vcopy_pixels(uint64_t dst, uint64_t src, uint64_t *code)
{
    *code = (int64_t)av_frame_copy((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

bool ff_vive_vcopy_free(uint64_t raw)
{
    AVFrame *f = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&f);
    return true;
}

bool ff_vive_vcopy_send(uint64_t job, uint64_t raw, uint64_t *code)
{
    CopyJob *c = (CopyJob *)(uintptr_t)job;
    *code = (int64_t)ff_filter_frame(c->out, (AVFrame *)(uintptr_t)raw);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    CopyFormats job = { ctx, in, out };
    uint64_t code;
    return vive_video_copy_query((uintptr_t)&job, AV_PIX_FMT_FLAG_HWACCEL, &code) ? (int)code : AVERROR_BUG;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    CopyJob job = { .out = inlink->dst->outputs[0] };
    uint64_t code;
    return vive_video_copy_frame((uintptr_t)&job, (uintptr_t)in, in->width, in->height,
                                (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR(EINVAL), &code) ? (int)code : AVERROR_BUG;
}
