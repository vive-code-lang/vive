/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg vectorscope, Copyright (c) 2015 Paul B Mahol. */
#include "video_vectorscope.h"

typedef struct {
    AVFilterLink *link;
    AVFrame *in, *out;
} VSCPicture;

typedef struct {
    uint8_t *data;
    size_t bytes;
} VSCPlane;

static VSCPicture *vsc_job(uint64_t job) { return (VSCPicture *)(uintptr_t)job; }
static AVFilterContext *vsc_context(uint64_t job) { return (AVFilterContext *)(uintptr_t)job; }

static VSCPlane vsc_output_plane(AVFrame *frame, unsigned p, uint64_t size)
{
    if (!frame->data[p])
        return (VSCPlane){ 0 };
    return (VSCPlane){ frame->data[p], (size - 1) * frame->linesize[p] + size * (size > 256 ? 2 : 1) };
}

bool vsc_formats_in(uint64_t job, uint64_t chroma, uint64_t *status)
{
    AVFilterLink *in = vsc_context(job)->inputs[0];
    *status = ff_formats_ref(ff_make_pixel_format_list(chroma ? in2_pix_fmts : in1_pix_fmts), &in->outcfg.formats);
    return true;
}

bool vsc_format_at(uint64_t job, uint64_t i, uint64_t *rgb, uint64_t *depth)
{
    AVFilterFormats *formats = vsc_context(job)->inputs[0]->incfg.formats;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(formats->formats[i]);
    *rgb = !!(desc->flags & AV_PIX_FMT_FLAG_RGB);
    *depth = desc->comp[0].depth;
    return true;
}

bool vsc_formats_out(uint64_t job, uint64_t rgb, uint64_t i, uint64_t *status)
{
    static const enum AVPixelFormat *const formats[2][4] = {
        { out_yuv8_pix_fmts, out_yuv9_pix_fmts, out_yuv10_pix_fmts, out_yuv12_pix_fmts },
        { out_rgb8_pix_fmts, out_rgb9_pix_fmts, out_rgb10_pix_fmts, out_rgb12_pix_fmts },
    };
    *status = ff_formats_ref(ff_make_pixel_format_list(formats[rgb][i]), &vsc_context(job)->outputs[0]->incfg.formats);
    return true;
}

static int query_formats(AVFilterContext *ctx)
{
    VectorscopeContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0];
    uint64_t status;
    return vive_vectorscope_formats((uintptr_t)ctx, s->x, s->y,
                                    in->incfg.formats ? in->incfg.formats->nb_formats : 0,
                                    !!in->outcfg.formats, AVERROR(EAGAIN), &status) ? (int)status : AVERROR_BUG;
}

static int config_input(AVFilterLink *in)
{
    VectorscopeContext *s = in->dst->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(in->format);
    uint64_t size, valid;
    /* FFmpeg's alpha-bearing high-depth GBR formats use the neutral background. */
    int neutral = !(in->format == AV_PIX_FMT_GBRP12 || in->format == AV_PIX_FMT_GBRP10 ||
                    in->format == AV_PIX_FMT_GBRP9 || in->format == AV_PIX_FMT_GBRAP || in->format == AV_PIX_FMT_GBRP);
    if (!vive_vectorscope_config(s->checked, sizeof(s->checked), in->w, in->h, desc->comp[0].depth,
                                 !(desc->flags & AV_PIX_FMT_FLAG_RGB), neutral, desc->log2_chroma_w,
                                 desc->log2_chroma_h, s->x, s->y, s->mode, av_float2int(s->lthreshold),
                                 av_float2int(s->hthreshold), &size, &valid))
        return AVERROR_BUG;
    if (!valid) {
        av_log(in->dst, AV_LOG_ERROR, "low threshold should be less than high threshold\n");
        return AVERROR(EINVAL);
    }
    s->size = size;
    return 0;
}

static int config_output(AVFilterLink *out)
{
    VectorscopeContext *s = out->src->priv;
    out->h = out->w = s->size;
    out->sample_aspect_ratio = (AVRational){ 1, 1 };
    s->peak_memory = av_calloc(s->size, s->size);
    return s->peak_memory ? 0 : AVERROR(ENOMEM);
}

bool vsc_allocate(uint64_t job, uint64_t *ok)
{
    VSCPicture *pic = vsc_job(job);
    pic->out = ff_get_video_buffer(pic->link, pic->link->w, pic->link->h);
    *ok = !!pic->out;
    if (pic->out) {
        av_frame_copy_props(pic->out, pic->in);
        pic->out->sample_aspect_ratio = pic->link->sample_aspect_ratio;
    }
    return true;
}

bool vsc_release(uint64_t job) { av_frame_free(&vsc_job(job)->in); return true; }

bool vsc_submit(uint64_t job, uint64_t *status)
{
    VSCPicture *pic = vsc_job(job);
    *status = ff_filter_frame(pic->link, pic->out);
    return true;
}

bool vsc_clear_plane(uint64_t job, uint64_t p, uint64_t size, uint64_t color)
{
    AVFrame *out = vsc_job(job)->out;
    VSCPlane plane = vsc_output_plane(out, p, size);
    return vive_vectorscope_fill(plane.data, plane.bytes, size, out->linesize[p], color, size > 256, HAVE_BIGENDIAN);
}

bool vsc_projection(uint64_t job, uint64_t w, uint64_t h, uint64_t hs, uint64_t vs,
                    uint64_t px, uint64_t py, uint64_t pd, uint64_t mode, uint64_t yuv, uint64_t size,
                    uint64_t intensity, uint64_t low, uint64_t high)
{
    VSCPicture *pic = vsc_job(job);
    const int planes[3] = { px, py, pd };
    VSCPlane out[3];
    AVBufferRef *input[3];
    uint8_t layout[56];
    for (int i = 0; i < 3; ++i) {
        int p = planes[i];
        input[i] = av_frame_get_plane_buffer(pic->in, p);
        AV_WL64(layout + i * 16, pic->in->data[p] - input[i]->data);
        AV_WL64(layout + i * 16 + 8, (int64_t)pic->in->linesize[p]);
        out[i] = vsc_output_plane(pic->out, i, size);
    }
    AV_WL64(layout + 48, pic->out->linesize[0]);
    return vive_vectorscope_project(input[0]->data, input[0]->size, input[1]->data, input[1]->size,
                                    input[2]->data, input[2]->size, layout, sizeof(layout),
                                    out[0].data, out[0].bytes, out[1].data, out[1].bytes,
                                    out[2].data, out[2].bytes, w, h, hs, vs, px, py, pd, mode,
                                    yuv, size, intensity, low, high, HAVE_BIGENDIAN);
}

bool vsc_envelope(uint64_t job, uint64_t p, uint64_t size, uint64_t mode)
{
    VSCPicture *pic = vsc_job(job);
    VectorscopeContext *s = pic->link->src->priv;
    VSCPlane plane = vsc_output_plane(pic->out, p, size);
    return vive_vectorscope_envelope(plane.data, plane.bytes, s->peak_memory, size * size,
                                     size, pic->out->linesize[0], mode, HAVE_BIGENDIAN);
}

bool vsc_finish(uint64_t job, uint64_t size, uint64_t mode, uint64_t yuv, uint64_t px,
                uint64_t py, uint64_t pd, uint64_t t0, uint64_t t1, uint64_t f0, uint64_t f1)
{
    AVFrame *out = vsc_job(job)->out;
    VSCPlane p[4];
    uint8_t strides[32];
    for (int i = 0; i < 4; ++i) {
        p[i] = vsc_output_plane(out, i, size);
        AV_WL64(strides + i * 8, (int64_t)out->linesize[i]);
    }
    return vive_vectorscope_finish(p[0].data, p[0].bytes, p[1].data, p[1].bytes, p[2].data, p[2].bytes,
                                   p[3].data, p[3].bytes, strides, sizeof(strides), size, mode, yuv,
                                   px, py, pd, t0, t1, f0, f1, HAVE_BIGENDIAN);
}

bool vsc_graticule(uint64_t job, uint64_t p, uint64_t size, uint64_t px, uint64_t py, uint64_t pd,
                   uint64_t type, uint64_t flags, uint64_t opacity, uint64_t cs)
{
    AVFrame *out = vsc_job(job)->out;
    VSCPlane plane = vsc_output_plane(out, p, size);
    return vive_vectorscope_graticule(plane.data, plane.bytes, (const uint8_t *)positions[cs], sizeof(positions[cs]),
                                     avpriv_cga_font_get(), 256 * 8, p, out->linesize[p], size, px, py, pd,
                                     type, flags, opacity, HAVE_BIGENDIAN);
}

bool vsc_flip(uint64_t job, uint64_t p, uint64_t size)
{
    AVFrame *out = vsc_job(job)->out;
    out->data[p] += (ptrdiff_t)(size - 1) * out->linesize[p];
    out->linesize[p] = -out->linesize[p];
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    VectorscopeContext *s = inlink->dst->priv;
    AVFilterLink *out = inlink->dst->outputs[0];
    VSCPicture pic = { .link = out, .in = in };
    uint64_t status;
    if (!vive_vectorscope_frame(s->checked, sizeof(s->checked), (uintptr_t)&pic, s->mode,
                                av_float2int(s->fintensity), av_float2int(s->bgopacity),
                                av_float2int(s->ftint[0]), av_float2int(s->ftint[1]),
                                s->envelope, s->graticule, av_float2int(s->opacity), s->flags,
                                s->colorspace, in->colorspace, av_pix_fmt_count_planes(out->format),
                                AVERROR(ENOMEM), &status)) {
        av_frame_free(&pic.in);
        av_frame_free(&pic.out);
        return AVERROR_BUG;
    }
    return status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    VectorscopeContext *s = ctx->priv;
    av_freep(&s->peak_memory);
}
