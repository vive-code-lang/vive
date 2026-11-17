/* SPDX-License-Identifier: LGPL-2.1-or-later */

#ifndef VIVE_TESTSRC_SOURCE_IO_H

#define VIVE_TESTSRC_SOURCE_IO_H

static AVFilterContext *testsrc_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }

static AVFrame *testsrc_picture(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool ff_vive_testsrc_wanted(uint64_t raw, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(testsrc_context(raw)->outputs[0]);
    return true;
}

bool ff_vive_testsrc_end(uint64_t raw, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(testsrc_context(raw)->outputs[0], (int)status, (int64_t)pts);
    return true;
}

bool ff_vive_testsrc_drop_cache(uint64_t raw)
{
    TestSourceContext *s = testsrc_context(raw)->priv;
    av_frame_free(&s->picref);
    return true;
}

bool ff_vive_testsrc_drop_lut(uint64_t raw)
{
    TestSourceContext *s = testsrc_context(raw)->priv;
    av_freep(&s->lut);
    return true;
}

bool ff_vive_testsrc_reset(uint64_t raw)
{
    TestSourceContext *s = testsrc_context(raw)->priv;
    s->draw_once_reset = 0;
    return true;
}

bool ff_vive_testsrc_get_frame(uint64_t raw, uint64_t *out)
{
    AVFilterContext *ctx = testsrc_context(raw);
    TestSourceContext *s = ctx->priv;
    AVFrame *frame = ff_get_video_buffer(ctx->outputs[0], s->w, s->h);
    *out = (uintptr_t)frame;
    return frame != NULL;
}

bool ff_vive_testsrc_store_cache(uint64_t raw, uint64_t frame)
{
    TestSourceContext *s = testsrc_context(raw)->priv;
    s->picref = testsrc_picture(frame);
    return true;
}

bool ff_vive_testsrc_clone(uint64_t raw, uint64_t *out)
{
    AVFrame *frame = av_frame_clone(testsrc_picture(raw));
    *out = (uintptr_t)frame;
    return frame != NULL;
}

bool ff_vive_testsrc_free(uint64_t raw)
{
    AVFrame *frame = testsrc_picture(raw);
    av_frame_free(&frame);
    return true;
}

bool ff_vive_testsrc_fill(uint64_t raw, uint64_t frame)
{
    AVFilterContext *ctx = testsrc_context(raw);
    TestSourceContext *s = ctx->priv;
    s->fill_picture_fn(ctx, testsrc_picture(frame));
    return true;
}

bool ff_vive_testsrc_flags(uint64_t raw, uint64_t *value)
{
    *value = (unsigned)testsrc_picture(raw)->flags;
    return true;
}

bool ff_vive_testsrc_stamp(uint64_t raw, uint64_t handle, uint64_t pts, uint64_t length,
                         uint64_t flags, uint64_t picture)
{
    TestSourceContext *s = testsrc_context(raw)->priv;
    AVFrame *frame = testsrc_picture(handle);
    frame->pts = pts; frame->duration = length; frame->flags = flags;
    frame->pict_type = picture; frame->sample_aspect_ratio = s->sar;
    return true;
}

bool ff_vive_testsrc_advance(uint64_t raw, uint64_t pts, uint64_t count)
{
    TestSourceContext *s = testsrc_context(raw)->priv;
    s->pts = pts; s->nb_frame = count;
    return true;
}

bool ff_vive_testsrc_advance_limit(uint64_t raw, uint64_t count)
{
    TestSourceContext *s = testsrc_context(raw)->priv;
    s->pts++;
    s->nb_frame = count;
    return true;
}

bool ff_vive_testsrc_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    *status = (int64_t)ff_filter_frame(testsrc_context(raw)->outputs[0], testsrc_picture(frame));
    return true;
}

bool ff_vive_hald_row(uint64_t raw, uint64_t y, uint64_t edge, uint64_t depth, uint64_t alpha,
                      uint64_t mapped, uint64_t planar, uint64_t planes, uint64_t step, uint64_t big, uint64_t scale)
{
    AVFrame *frame = testsrc_picture(raw);
    uint8_t *rows[4] = { 0 };
    size_t sizes[4] = { 0 };
    size_t bytes = (size_t)frame->width * (depth > 8 ? 2 : 1);
    for (unsigned p = 0; p < planes; p++) {
        rows[p] = frame->data[p] + (ptrdiff_t)y * frame->linesize[p];
        sizes[p] = planar ? bytes : bytes * step;
    }
    return vive_hald_samples(rows[0], sizes[0], rows[1], sizes[1], rows[2], sizes[2], rows[3], sizes[3],
                             y, frame->width, edge, depth, alpha, mapped, planar, planes, step, big, scale);
}

bool ff_vive_spectrum_row(uint64_t address, uint64_t y, uint64_t height, uint64_t width, uint64_t kind, uint64_t big)
{
    AVFrame *frame = testsrc_picture(address);
    const size_t size = width * sizeof(float);
    return vive_spectrum_row(frame->data[2] + (ptrdiff_t)y * frame->linesize[2], size,
                             frame->data[0] + (ptrdiff_t)y * frame->linesize[0], size,
                             frame->data[1] + (ptrdiff_t)y * frame->linesize[1], size, y, height, width, kind, big);
}

bool ff_vive_bar_span(uint64_t address, uint64_t plane, uint64_t y, uint64_t x, uint64_t bytes, uint64_t color)
{
    AVFrame *f = testsrc_picture(address);
    return vive_bar_fill(f->data[plane] + (ptrdiff_t)y * f->linesize[plane] + x, bytes, color);
}

static inline void ff_vive_ramp_frame(AVFrame *frame, unsigned yuv, unsigned complement)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(frame->format);
    uint32_t fields[4];
    for (unsigned i = 0; i < 4; i++) {
        const AVComponentDescriptor *c = &d->comp[i];
        fields[i] = c->plane | (c->step << 4) | (c->offset << 8) | (c->shift << 16) | ((uint32_t)c->depth << 24);
    }
    av_assert0(vive_ramp_paint((uintptr_t)frame, frame->width, frame->height, yuv, complement,
                               av_pix_fmt_count_planes(frame->format), d->nb_components,
                               fields[0], fields[1], fields[2], fields[3], HAVE_BIGENDIAN));
}

bool ff_vive_ramp_plane(uint64_t address, uint64_t p, uint64_t y, uint64_t step, uint64_t unit,
                        uint64_t kind, uint64_t desc, uint64_t band, uint64_t neutral, uint64_t maximum)
{
    AVFrame *frame = testsrc_picture(address);
    uint8_t *row = frame->data[p] + (ptrdiff_t)y * frame->linesize[p];
    return vive_ramp_line(row, frame->width * step, frame->width, step, unit, kind, desc, band, neutral, maximum);
}

bool ff_vive_classic_row(uint64_t raw, uint64_t y, uint64_t w, uint64_t h, uint64_t quad, uint64_t gradient, uint64_t kind)
{
    AVFrame *f = testsrc_picture(raw);
    return vive_classic_row(f->data[0] + (ptrdiff_t)y * f->linesize[0], w * 3, y, w, h, quad, gradient, kind);
}

bool ff_vive_classic_span(uint64_t raw, uint64_t x, uint64_t y, uint64_t bytes, uint64_t color)
{
    AVFrame *f = testsrc_picture(raw);
    return vive_bar_fill(f->data[0] + (ptrdiff_t)y * f->linesize[0] + x * 3, bytes, color);
}

static int testsrc_activate(AVFilterContext *ctx)
{
    TestSourceContext *s = ctx->priv;
    uint64_t result;
    return vive_testsrc_activate((uintptr_t)ctx, s->pts, s->nb_frame, s->duration,
                                s->time_base.num, s->time_base.den, s->draw_once,
                                s->draw_once_reset, (uintptr_t)s->picref, FFERROR_NOT_READY,
                                AVERROR(ENOMEM), AVERROR_EOF, AV_FRAME_FLAG_KEY,
                                AV_FRAME_FLAG_INTERLACED, AV_PICTURE_TYPE_I, AVERROR_BUG, &result)
         ? (int)result : AVERROR_BUG;
}

static av_cold void testsrc_uninit(AVFilterContext *ctx)
{
    av_assert0(vive_testsrc_uninit((uintptr_t)ctx));
}
#endif
