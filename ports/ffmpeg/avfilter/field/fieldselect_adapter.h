/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_fieldselect.h"
#define VIVE_PLANE_ROWS vive_fieldselect_rows_within
#include "vive_filter_planes.h"

bool ff_vive_fieldselect_configure(uint64_t raw, uint64_t width, uint64_t height, uint64_t view_height)
{
    AVFilterLink *out=(void *)(uintptr_t)raw;
    AVFilterContext *ctx=out->src;
    FieldContext *s=ctx->priv;
    const ptrdiff_t unit[4]={1,1,1,1};
    static const char *const names[]={"top","bottom"};
    out->w=width;
    out->h=height;
    s->nb_planes=av_pix_fmt_count_planes(out->format);
    if (s->nb_planes>0 &&
        (av_image_fill_linesizes(s->width,out->format,out->w)<0 ||
         av_image_fill_plane_sizes(s->rows,out->format,view_height,unit)<0))
        return false;
    av_log(ctx,AV_LOG_VERBOSE,"w:%d h:%d type:%s -> w:%d h:%d\n",
           ctx->inputs[0]->w,ctx->inputs[0]->h,names[s->type],out->w,out->h);
    return true;
}

static int config_props_output(AVFilterLink *out)
{
    AVFilterLink *in=out->src->inputs[0];
    const FieldContext *s=out->src->priv;
    return vive_fieldselect_config((uintptr_t)out,in->w,in->h,s->type) ? 0 : AVERROR_INVALIDDATA;
}

bool ff_vive_fieldselect_header(uint64_t raw, uint64_t height, uint64_t flags)
{
    AVFrame *frame=(void *)(uintptr_t)raw;
    frame->height=height;
    frame->flags=flags;
    return true;
}

bool ff_vive_fieldselect_row(uint64_t raw, uint64_t plane, uint64_t *base, uint64_t *pitch)
{
    AVFrame *frame=(void *)(uintptr_t)raw;
    *base=(uintptr_t)frame->data[plane];
    *pitch=(int64_t)frame->linesize[plane];
    return true;
}

bool ff_vive_fieldselect_project(uint64_t raw, uint64_t handle, uint64_t plane, uint64_t base, uint64_t pitch)
{
    AVFilterContext *ctx=(void *)(uintptr_t)raw;
    FieldContext *s=ctx->priv;
    AVFrame *frame=(void *)(uintptr_t)handle;
    frame->data[plane]=(uint8_t *)(uintptr_t)base;
    frame->linesize[plane]=(int)pitch;
    return base && (!frame->buf[0] ||
           ff_vive_plane_owner(frame,plane,s->width[plane],s->rows[plane],frame->linesize[plane]));
}

bool ff_vive_fieldselect_release(uint64_t raw)
{
    AVFrame *frame=(void *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_fieldselect_send(uint64_t raw, uint64_t handle, uint64_t *status)
{
    AVFilterContext *ctx=(void *)(uintptr_t)raw;
    *status=(int64_t)ff_filter_frame(ctx->outputs[0],(AVFrame *)(uintptr_t)handle);
    return true;
}

static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    AVFilterContext *ctx=in->dst;
    FieldContext *s=ctx->priv;
    uint64_t status;
    return vive_fieldselect_frame((uintptr_t)ctx,(uintptr_t)frame,s->type,s->nb_planes,ctx->outputs[0]->h,
                                  frame->flags,AV_FRAME_FLAG_INTERLACED,(int64_t)AVERROR_INVALIDDATA,&status)
           ? (int)status : AVERROR_BUG;
}
