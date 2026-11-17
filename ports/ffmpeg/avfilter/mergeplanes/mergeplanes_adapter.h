/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_mergeplanes.h"
#define VIVE_PLANE_ROWS vive_merge_rows_within
#include "vive_filter_view.h"

static int process_frame(FFFrameSync *fs);

bool ff_vive_merge_current(uint64_t raw,uint64_t i,uint64_t *src,uint64_t *plane)
{
    MergePlanesContext *s = ((AVFilterContext *)(uintptr_t)raw)->priv;
    *src = s->map[i].input;
    *plane = s->map[i].plane;
    return true;
}

bool ff_vive_merge_set_map(uint64_t raw,uint64_t i,uint64_t src,uint64_t plane,uint64_t inputs)
{
    MergePlanesContext *s = ((AVFilterContext *)(uintptr_t)raw)->priv;
    s->map[i] = (Mapping){ .input=src, .plane=plane };
    s->nb_inputs = inputs;
    return true;
}

bool ff_vive_merge_name(uint64_t i,uint64_t *raw)
{
    *raw = (uintptr_t)av_asprintf("in%u", (unsigned)i);
    return *raw != 0;
}

bool ff_vive_merge_append(uint64_t raw,uint64_t address,uint64_t *status)
{
    AVFilterPad pad = { .name=(const char *)(uintptr_t)address, .type=AVMEDIA_TYPE_VIDEO };
    *status = (int64_t)ff_append_inpad_free_name((void *)(uintptr_t)raw, &pad);
    return true;
}

bool ff_vive_merge_message(uint64_t raw,uint64_t reason)
{
    av_log((void *)(uintptr_t)raw,AV_LOG_ERROR,"%s\n",reason ? "Mapping with out of range input and/or plane number." :
                                              "Only planar formats with more than one component are supported.");
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    MergePlanesContext *s=ctx->priv;
    uint64_t status;
    s->outdesc=av_pix_fmt_desc_get(s->out_fmt);
    s->nb_planes=av_pix_fmt_count_planes(s->out_fmt);
    return vive_merge_init((uintptr_t)ctx,s->outdesc && (s->outdesc->flags & AV_PIX_FMT_FLAG_PLANAR),
                           s->outdesc ? s->outdesc->nb_components : 0,s->nb_planes,s->mapping,
                           (int64_t)AVERROR(ENOMEM),(int64_t)AVERROR(EINVAL),&status) ? (int)status : AVERROR_BUG;
}

typedef struct MergeFormats {
    AVFilterFormatsConfig **inputs, **output;
    AVFilterFormats *formats;
    enum AVPixelFormat fmt;
} MergeFormats;

bool ff_vive_merge_descriptor(uint64_t raw,uint64_t i,uint64_t *depth,uint64_t *be,uint64_t *planes,uint64_t *components,uint64_t *planar)
{
    const AVPixFmtDescriptor *d=av_pix_fmt_desc_get(i);
    if (!d) return false;
    *depth=d->comp[0].depth; *be=d->flags & AV_PIX_FMT_FLAG_BE;
    *planes=av_pix_fmt_count_planes(i); *components=d->nb_components; *planar=d->flags & AV_PIX_FMT_FLAG_PLANAR;
    return true;
}

bool ff_vive_merge_add_format(uint64_t raw,uint64_t i,uint64_t *ret)
{
    MergeFormats *job=(void *)(uintptr_t)raw;
    *ret=(int64_t)ff_add_format(&job->formats, i);
    return true;
}

bool ff_vive_merge_ref_input(uint64_t raw,uint64_t i,uint64_t *ret)
{
    MergeFormats *job=(void *)(uintptr_t)raw;
    *ret=(int64_t)ff_formats_ref(job->formats, &job->inputs[i]->formats);
    return true;
}

bool ff_vive_merge_add_output(uint64_t raw,uint64_t *ret)
{
    MergeFormats *job=(void *)(uintptr_t)raw;
    job->formats=NULL; /* Each input link now owns its reference to the old list. */
    *ret=(int64_t)ff_add_format(&job->formats, job->fmt);
    return true;
}

bool ff_vive_merge_ref_output(uint64_t raw,uint64_t *ret)
{
    MergeFormats *job=(void *)(uintptr_t)raw;
    *ret=(int64_t)ff_formats_ref(job->formats, &job->output[0]->formats);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **cfg_in, AVFilterFormatsConfig **cfg_out)
{
    const MergePlanesContext *s=ctx->priv;
    MergeFormats job={ .inputs=cfg_in, .output=cfg_out, .fmt=s->out_fmt };
    uint64_t status;
    return vive_merge_formats((uintptr_t)&job,s->nb_inputs,s->outdesc->comp[0].depth,
                              s->outdesc->flags & AV_PIX_FMT_FLAG_BE,s->nb_planes,s->outdesc->nb_components,
                              &status) ? (int)status : AVERROR_BUG;
}

bool ff_vive_merge_begin(uint64_t raw,uint64_t *status)
{
    AVFilterLink *out=(void *)(uintptr_t)raw;
    MergePlanesContext *s=out->src->priv;
    *status=(int64_t)ff_framesync_init(&s->fs,out->src,s->nb_inputs);
    return true;
}

bool ff_vive_merge_bind_output(uint64_t raw,uint64_t master,uint64_t *num,uint64_t *den)
{
    AVFilterLink *out=(void *)(uintptr_t)raw, *in=out->src->inputs[master];
    MergePlanesContext *s=out->src->priv;
    s->fs.opaque=s; s->fs.on_event=process_frame;
    out->w=in->w; out->h=in->h; out->time_base=in->time_base;
    out->sample_aspect_ratio=in->sample_aspect_ratio;
    ff_filter_link(out)->frame_rate=ff_filter_link(in)->frame_rate;
    *num=(int64_t)in->sample_aspect_ratio.num; *den=(int64_t)in->sample_aspect_ratio.den;
    return true;
}

bool ff_vive_merge_link_input(uint64_t raw,uint64_t i,uint64_t *num,uint64_t *den)
{
    AVFilterLink *out=(void *)(uintptr_t)raw, *in=out->src->inputs[i];
    MergePlanesContext *s=out->src->priv;
    s->indesc[i]=av_pix_fmt_desc_get(in->format);
    *num=(int64_t)in->sample_aspect_ratio.num; *den=(int64_t)in->sample_aspect_ratio.den;
    return true;
}

bool ff_vive_merge_sync_input(uint64_t raw,uint64_t i,uint64_t sync,uint64_t before,uint64_t after)
{
    AVFilterLink *out=(void *)(uintptr_t)raw;
    MergePlanesContext *s=out->src->priv;
    FFFrameSyncIn *in=&s->fs.in[i];
    in->time_base=out->src->inputs[i]->time_base;
    in->sync=sync; in->before=before; in->after=after;
    return true;
}

bool ff_vive_merge_config_map(uint64_t raw,uint64_t dest,uint64_t *src,uint64_t *plane,uint64_t *count)
{
    AVFilterLink *out=(void *)(uintptr_t)raw;
    MergePlanesContext *s=out->src->priv;
    *src=s->map[dest].input; *plane=s->map[dest].plane;
    *count=av_pix_fmt_count_planes(out->src->inputs[*src]->format);
    return true;
}

bool ff_vive_merge_slot(uint64_t raw,uint64_t stream,uint64_t i,uint64_t *plane,uint64_t *step,uint64_t *offset,uint64_t *shift,uint64_t *depth)
{
    AVFilterLink *out=(void *)(uintptr_t)raw;
    MergePlanesContext *s=out->src->priv;
    const AVPixFmtDescriptor *d=stream==4 ? s->outdesc : s->indesc[stream];
    if (i>=d->nb_components) return false;
    const AVComponentDescriptor c=d->comp[i];
    *plane=c.plane; *step=c.step; *offset=c.offset; *shift=c.shift; *depth=c.depth;
    return true;
}

static bool plane_size(enum AVPixelFormat fmt,int width,int height,unsigned plane,size_t *bytes,size_t *rows)
{
    const ptrdiff_t unit[4]={1,1,1,1};
    size_t heights[4];
    int size=av_image_get_linesize(fmt,width,plane);
    if (size<0 || av_image_fill_plane_sizes(heights,fmt,height,unit)<0) return false;
    *bytes=size; *rows=heights[plane];
    return true;
}

bool ff_vive_merge_size(uint64_t raw,uint64_t stream,uint64_t plane,uint64_t *width,uint64_t *height)
{
    AVFilterLink *out=(void *)(uintptr_t)raw, *in=stream==4 ? out : out->src->inputs[stream];
    size_t bytes,rows;
    if (!plane_size(in->format,in->w,in->h,plane,&bytes,&rows)) return false;
    *width=bytes; *height=rows;
    return true;
}

bool ff_vive_merge_set_size(uint64_t raw,uint64_t p,uint64_t width,uint64_t height)
{
    MergePlanesContext *s=((AVFilterLink *)(uintptr_t)raw)->src->priv;
    s->planewidth[p]=width; s->planeheight[p]=height;
    return true;
}

bool ff_vive_merge_report(uint64_t raw,uint64_t why,uint64_t dst,uint64_t src,uint64_t plane,uint64_t a,uint64_t b)
{
    AVFilterLink *out=(void *)(uintptr_t)raw;
    AVFilterContext *ctx=out->src;
    if (!why) {
        av_log(ctx,AV_LOG_ERROR,"input #%d link %s SAR %d:%d does not match output link %s SAR %d:%d\n",
               (int)src,ctx->input_pads[src].name,(int)a,(int)b,ctx->output_pads[0].name,
               out->sample_aspect_ratio.num,out->sample_aspect_ratio.den);
    } else if (why==1) {
        av_log(ctx,AV_LOG_ERROR,"input %d does not have %d plane\n",(int)src,(int)plane);
    } else if (why==3) {
        av_log(ctx,AV_LOG_ERROR,"output plane %d cannot represent input %d plane %d component layout\n",(int)dst,(int)src,(int)plane);
    } else {
        const char *field=why==2 ? "depth" : why==4 ? "width" : "height";
        av_log(ctx,AV_LOG_ERROR,"output plane %d %s %d does not match input %d plane %d %s %d\n",
               (int)dst,field,(int)a,(int)src,(int)plane,field,(int)b);
    }
    return true;
}

bool ff_vive_merge_configure(uint64_t raw,uint64_t *ret)
{
    MergePlanesContext *s=((AVFilterLink *)(uintptr_t)raw)->src->priv;
    *ret=(int64_t)ff_framesync_configure(&s->fs);
    return true;
}

static int config_output(AVFilterLink *out)
{
    MergePlanesContext *s=out->src->priv;
    uint64_t status;
    return vive_merge_config((uintptr_t)out,s->nb_inputs,s->nb_planes,EXT_STOP,(int64_t)AVERROR(EINVAL),&status) ? (int)status : AVERROR_BUG;
}

typedef struct MergeFrameJob {
    FFFrameSync *fs;
    AVFrame *input[4], *output;
    VivePlaneView planes[20];
} MergeFrameJob;

bool ff_vive_merge_borrow(uint64_t raw,uint64_t i,uint64_t *status)
{
    MergeFrameJob *job=(void *)(uintptr_t)raw;
    *status=(int64_t)ff_framesync_get_frame(job->fs,i,&job->input[i],0);
    return true;
}

bool ff_vive_merge_allocate(uint64_t raw,uint64_t *addr)
{
    MergeFrameJob *job=(void *)(uintptr_t)raw;
    AVFilterLink *out=job->fs->parent->outputs[0];
    job->output=ff_get_video_buffer(out,out->w,out->h);
    *addr=(uintptr_t)job->output;
    return *addr != 0;
}

bool ff_vive_merge_timestamp(uint64_t raw,uint64_t addr)
{
    MergeFrameJob *job=(void *)(uintptr_t)raw;
    AVFrame *out=(void *)(uintptr_t)addr;
    out->pts=av_rescale_q(job->fs->pts,job->fs->time_base,job->fs->parent->outputs[0]->time_base);
    return true;
}

bool ff_vive_merge_project(uint64_t raw,uint64_t stream,uint64_t plane)
{
    MergeFrameJob *job=(void *)(uintptr_t)raw;
    AVFrame *f=stream==4 ? job->output : job->input[stream];
    size_t bytes,rows;
    if (!f || !plane_size(f->format,f->width,f->height,plane,&bytes,&rows)) return false;
    if (!bytes && rows) { bytes=rows; rows=1; } /* The ancillary PAL8 palette is a single table. */
    return ff_vive_project_plane(&job->planes[4*stream+plane],f,plane,bytes,rows,stream==4);
}

bool ff_vive_merge_grid(uint64_t raw,uint64_t i,uint64_t *low,uint64_t *width,uint64_t *rows,uint64_t *pitch)
{
    const VivePlaneView *v=&((MergeFrameJob *)(uintptr_t)raw)->planes[i];
    *low=v->low; *width=v->width; *rows=v->rows; *pitch=v->stride<0 ? -(int64_t)v->stride : v->stride;
    return true;
}

bool ff_vive_merge_selected(uint64_t raw,uint64_t p,uint64_t *stream,uint64_t *physical,uint64_t *width,uint64_t *rows)
{
    const MergePlanesContext *s=((MergeFrameJob *)(uintptr_t)raw)->fs->opaque;
    *stream=s->map[p].input; *physical=s->map[p].plane; *width=s->planewidth[p]; *rows=s->planeheight[p];
    return true;
}

bool ff_vive_merge_copy_row(uint64_t raw,uint64_t p,uint64_t y)
{
    MergeFrameJob *job=(void *)(uintptr_t)raw;
    const MergePlanesContext *s=job->fs->opaque;
    const Mapping map=s->map[p];
    const VivePlaneView *in=&job->planes[4*map.input+map.plane], *out=&job->planes[16+p];
    uint64_t copied;
    if (in->width!=out->width || y>=in->rows || y>=out->rows) return false;
    return vive_merge_row(in->top+(int64_t)y*in->stride,in->width,
                          out->top+(int64_t)y*out->stride,out->width,&copied);
}

bool ff_vive_merge_send(uint64_t raw,uint64_t addr,uint64_t *status)
{
    MergeFrameJob *job=(void *)(uintptr_t)raw;
    *status=(int64_t)ff_filter_frame(job->fs->parent->outputs[0],(void *)(uintptr_t)addr);
    return true;
}

bool ff_vive_merge_release(uint64_t addr)
{
    AVFrame *frame=(void *)(uintptr_t)addr;
    av_frame_free(&frame);
    return true;
}

static int process_frame(FFFrameSync *fs)
{
    const MergePlanesContext *s=fs->opaque;
    MergeFrameJob job={ .fs=fs };
    uint64_t result;
    return vive_merge_frame((uintptr_t)&job,s->nb_inputs,s->nb_planes,(int64_t)AVERROR(ENOMEM),
                            (int64_t)AVERROR(EINVAL),&result) ? (int)result : AVERROR_BUG;
}
