/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_waveform.h>
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"

static AVFilterContext *graph(uint64_t handle)
{
    return (AVFilterContext *)(uintptr_t)handle;
}

bool vwf_formats_in(uint64_t handle, uint64_t group, uint64_t *rc)
{
    const enum AVPixelFormat *input[] = { in_lowpass_pix_fmts, in_flat_pix_fmts, in_color_pix_fmts };
    *rc = ff_formats_ref(ff_make_pixel_format_list(input[group]), &graph(handle)->inputs[0]->outcfg.formats);
    return true;
}

bool vwf_format_at(uint64_t handle, uint64_t output, uint64_t index,
                   uint64_t *rgb, uint64_t *bits, uint64_t *components)
{
    AVFilterLink *l = graph(handle)->inputs[0];
    const AVFilterFormats *f = output ? l->outcfg.formats : l->incfg.formats;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(f->formats[index]);
    *rgb = !!(desc->flags & AV_PIX_FMT_FLAG_RGB);
    *bits = desc->comp[0].depth;
    *components = desc->nb_components;
    return true;
}

bool vwf_formats_out(uint64_t handle, uint64_t group, uint64_t index, uint64_t *rc)
{
#define PLANES(t) { out_##t##8_lowpass_pix_fmts, out_##t##9_lowpass_pix_fmts, out_##t##10_lowpass_pix_fmts, out_##t##12_lowpass_pix_fmts }
    const enum AVPixelFormat *const output[3][4] = { PLANES(gray), PLANES(rgb), PLANES(yuv) };
#undef PLANES
    *rc = ff_formats_ref(ff_make_pixel_format_list(output[group][index]), &graph(handle)->outputs[0]->incfg.formats);
    return true;
}

static int query_formats(AVFilterContext *ctx)
{
    WaveformContext *s = ctx->priv;
    AVFilterLink *l = ctx->inputs[0];
    uint64_t rc;
    return vive_waveform_formats((uintptr_t)ctx, s->filter, s->input,
                                 l->incfg.formats ? l->incfg.formats->nb_formats : 0,
                                 l->outcfg.formats != NULL, AVERROR(EAGAIN), &rc) ? (int)rc : AVERROR_BUG;
}

static int config_input(AVFilterLink *l)
{
    static const struct { const GraticuleLines *data; int lines; } grid[] = {
#define TABLE(a) { a, FF_ARRAY_ELEMS(a) }
#define SIZES(a) TABLE(a##8), TABLE(a##9), TABLE(a##10), TABLE(a##12)
        SIZES(digital), SIZES(millivolts), SIZES(ire),
        SIZES(aflat_digital), SIZES(aflat_millivolts), SIZES(aflat_ire),
        SIZES(flat_digital), SIZES(flat_millivolts), SIZES(flat_ire), SIZES(chroma_digital),
#undef SIZES
#undef TABLE
    };
    WaveformContext *s = l->dst->priv;
    uint64_t size, table;
    s->desc = av_pix_fmt_desc_get(l->format);
    s->ncomp = s->desc->nb_components;
    s->bits = s->desc->comp[0].depth;
    s->max = 1 << s->bits;
    if (!vive_waveform_model(s->bits, s->filter, s->scale, &size, &table))
        return AVERROR_BUG;
    s->size = size;
    s->glines = grid[table].data;
    s->nb_glines = grid[table].lines;
    s->rgb = !!(s->desc->flags & AV_PIX_FMT_FLAG_RGB);
    return 0;
}

static unsigned plane_map(const AVPixFmtDescriptor *desc)
{
    unsigned map = 0;
    for (int k = 0; k < desc->nb_components; k++)
        map |= desc->comp[k].plane << (k * 8);
    return map;
}

static int config_output(AVFilterLink *l)
{
    AVFilterLink *in = l->src->inputs[0];
    WaveformContext *s = l->src->priv;
    uint64_t count,w,h,extent,num,den;
    if (!vive_waveform_dimensions(in->w, in->h, s->ncomp, s->pcomp, s->size, s->mode, s->display, s->fitmode,
                                  &count, &w, &h, &extent, &num, &den))
        return AVERROR_BUG;
    if (!count)
        return AVERROR(EINVAL);
    l->w = w;
    l->h = h;
    s->odesc = av_pix_fmt_desc_get(l->format);
    s->dcomp = s->odesc->nb_components;
    av_freep(&s->peak);
    s->peak = av_malloc_array(extent, 32 * sizeof(*s->peak));
    if (!s->peak)
        return AVERROR(ENOMEM);
    if (!vive_waveform_peak_init((uint8_t *)s->peak,extent * 32 * sizeof(*s->peak),extent,
                                 s->ncomp,s->pcomp,plane_map(s->desc),s->size,s->display))
        return AVERROR_BUG;
    av_reduce(&l->sample_aspect_ratio.num, &l->sample_aspect_ratio.den, num, den, INT_MAX);
    return 0;
}

typedef struct InputPlane {
    const uint8_t *data;
    size_t length, first;
    ptrdiff_t stride;
} InputPlane;

typedef struct WaveJob {
    AVFilterContext *ctx;
    WaveformContext *s;
    AVFrame *in, *out;
    InputPlane src[4];
    int component, plane, x, y, amount, t0, t1;
} WaveJob;

static WaveJob *job(uint64_t handle)
{
    return (WaveJob *)(uintptr_t)handle;
}

#define OUTPUT(j, p) (j)->out->data[p], (size_t)(j)->out->height * (j)->out->linesize[p]
#define INPUT(j, p) (j)->src[p].data, (j)->src[p].length

bool vwf_allocate(uint64_t handle, uint64_t *ok)
{
    WaveJob *j = job(handle);
    AVFilterLink *l = j->ctx->outputs[0];
    *ok = !!(j->out = ff_get_video_buffer(l, l->w, l->h));
    return true;
}

bool vwf_release(uint64_t handle)
{
    WaveJob *j = job(handle);
    if (j->out) {
        av_frame_copy_props(j->out, j->in);
        j->out->color_range = AVCOL_RANGE_JPEG;
        j->out->sample_aspect_ratio = j->ctx->outputs[0]->sample_aspect_ratio;
    }
    av_frame_free(&j->in);
    return true;
}

bool vwf_submit(uint64_t handle, uint64_t *rc)
{
    WaveJob *j = job(handle);
    *rc = ff_filter_frame(j->ctx->outputs[0], j->out);
    j->out = NULL;
    return true;
}

bool vwf_fill(uint64_t handle, uint64_t p, uint64_t top, uint64_t value)
{
    WaveJob *j = job(handle);
    return vive_waveform_fill(OUTPUT(j,p),j->out->linesize[p],j->out->width,j->out->height,
                              top,value,HAVE_BIGENDIAN);
}

bool vwf_lowpass(uint64_t handle, uint64_t p, uint64_t dst, uint64_t sx, uint64_t sy, uint64_t index, uint64_t jobs)
{
    WaveJob *j = job(handle);
    const WaveformContext *s = j->s;
    return vive_waveform_lowpass(INPUT(j,p), OUTPUT(j,dst), j->src[p].first, j->src[p].stride,
                                  j->out->linesize[dst], j->in->width, j->in->height, sx, sy,
                                  j->x,j->y,s->max-1,j->amount,s->mode,s->mirror,index,jobs,HAVE_BIGENDIAN);
}

bool vwf_tint(uint64_t handle, uint64_t p, uint64_t sx, uint64_t sy, uint64_t tint, uint64_t index,uint64_t jobs)
{
    WaveJob *j = job(handle);
    return vive_waveform_tint(OUTPUT(j,0), OUTPUT(j,p), j->out->linesize[p], j->in->width, j->in->height,
                              sx,sy,j->x,j->y,j->s->max-1,0,tint,j->s->mode,index,jobs,HAVE_BIGENDIAN);
}

bool vwf_components(uint64_t handle, uint64_t p0, uint64_t p1, uint64_t p2,
                    uint64_t dst,uint64_t sx, uint64_t sy, uint64_t role, uint64_t index, uint64_t jobs)
{
    WaveJob *j = job(handle);
    const WaveformContext *s = j->s;
    uint8_t layout[48];
    unsigned planes[]={p0,p1,p2};
    for (int i=0;i<3;i++) {
        AV_WL64(layout+i*16, j->src[planes[i]].first);
        AV_WL64(layout+i*16+8, j->src[planes[i]].stride);
    }
    return vive_waveform_components(INPUT(j,p0),INPUT(j,p1),INPUT(j,p2),layout,sizeof(layout),
                                    OUTPUT(j,dst),j->out->linesize[dst],j->in->width,j->in->height,
                                    sx,sy,j->x,j->y,s->size,s->max-1,j->amount,s->mode,s->mirror,s->filter,
                                    role,index,jobs,HAVE_BIGENDIAN);
}

static int wave_slice(AVFilterContext *ctx, void *arg, int index, int jobs)
{
    WaveJob *j = arg;
    const WaveformContext *s = j->s;
    return vive_waveform_slice((uintptr_t)j, j->component, j->plane, s->ncomp,s->filter,s->display,s->rgb,
                               s->desc->log2_chroma_w, s->desc->log2_chroma_h, j->out->data[1]!=NULL,
                               j->t0,j->t1,index,jobs) ? 0 : AVERROR_BUG;
}

bool vwf_jobs(uint64_t handle, uint64_t component, uint64_t plane, uint64_t x, uint64_t y,
              uint64_t amount, uint64_t t0, uint64_t t1)
{
    WaveJob *j = job(handle);
    j->component=component;
    j->plane=plane;
    j->x=x;
    j->y=y;
    j->amount=amount;
    j->t0=t0;
    j->t1=t1;
    ff_filter_execute(j->ctx, wave_slice, j, NULL, ff_filter_get_nb_threads(j->ctx));
    return true;
}

bool vwf_outline(uint64_t handle, uint64_t plane, uint64_t target, uint64_t extent, uint64_t start,
                 uint64_t end, uint64_t offset, uint64_t envelope, uint64_t column, uint64_t top, uint64_t bg)
{
    WaveJob *j = job(handle);
    return vive_waveform_envelope(OUTPUT(j,target), (uint8_t *)j->s->peak, extent * 32 * sizeof(int),
                                  j->out->linesize[target], extent,start,end,offset,plane,target,
                                  envelope,column,top,bg,HAVE_BIGENDIAN);
}

bool vwf_grid(uint64_t handle, uint64_t p, uint64_t component, uint64_t x, uint64_t y, uint64_t span)
{
    WaveJob *j = job(handle);
    const WaveformContext *s = j->s;
    return vive_waveform_graticule(OUTPUT(j,p),(const uint8_t *)s->glines,sizeof(*s->glines)*s->nb_glines,
                                   avpriv_cga_font_get(), 256*8, j->out->linesize[p],s->nb_glines,
                                   s->size,s->max-1,component,x,y,span,s->mode,s->mirror,s->flags,s->graticule,
                                   p,s->ncomp,av_float2int(s->opacity),sizeof(GraticuleLine),
                                   offsetof(GraticuleLine,pos),HAVE_BIGENDIAN);
}

static int filter_frame(AVFilterLink *l, AVFrame *in)
{
    WaveformContext *s = l->dst->priv;
    WaveJob j = { .in=in, .ctx=l->dst, .s=s };
    uint64_t rc;
    for (int p = 0; p < s->ncomp; p++) {
        int shift = (p == 1 || p == 2) ? s->desc->log2_chroma_h : 0;
        ptrdiff_t stride = in->linesize[p];
        ptrdiff_t height = AV_CEIL_RSHIFT(in->height,shift);
        size_t first = stride < 0 ? (1-height)*stride : 0;
        j.src[p]=(InputPlane){ in->data[p]-first,height*FFABS(stride),first,stride };
    }
    if (!vive_waveform_frame((uintptr_t)&j, in->width, in->height, s->size,s->max-1,s->ncomp,s->dcomp,
                             plane_map(s->desc),plane_map(s->odesc),s->pcomp,s->mode,s->display,s->rgb,
                             s->filter,s->envelope,s->graticule,av_float2int(s->fintensity),
                             av_float2int(s->bgopacity),av_float2int(s->ftint[0]),av_float2int(s->ftint[1]),
                             AVERROR(ENOMEM), &rc)) {
        av_frame_free(&j.in);
        av_frame_free(&j.out);
        return AVERROR_BUG;
    }
    return (int)rc;
}

#undef INPUT
#undef OUTPUT
