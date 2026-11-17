/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_separate.h"
#define VIVE_PLANE_ROWS vive_separate_rows_within
#include "vive_filter_planes.h"

bool ff_vive_separatefields_config(uint64_t raw, uint64_t w, uint64_t h, uint64_t tn, uint64_t td, uint64_t fn, uint64_t fd)
{
    AVFilterLink *out = (void *)(uintptr_t)raw;
    SeparateFieldsContext *s = out->src->priv;
    out->w = w;
    out->h = h;
    out->time_base = (AVRational){ (int)tn, (int)td };
    ff_filter_link(out)->frame_rate = (AVRational){ (int)fn, (int)fd };
    s->nb_planes = av_pix_fmt_count_planes(out->format);
    if (s->nb_planes > 0) {
        const ptrdiff_t unit[4] = { 1, 1, 1, 1 };
        if (av_image_fill_linesizes(s->width, out->format, out->w) < 0 ||
            av_image_fill_plane_sizes(s->rows, out->format, out->h, unit) < 0)
            return false;
    }
    return true;
}

bool ff_vive_separatefields_odd(uint64_t raw)
{
    AVFilterLink *out = (void *)(uintptr_t)raw;
    av_log(out->src, AV_LOG_ERROR, "height must be even\n");
    return true;
}

static int config_props_output(AVFilterLink *out)
{
    AVFilterLink *in = out->src->inputs[0];
    AVRational rate = ff_filter_link(in)->frame_rate;
    uint64_t status;
    return vive_separate_config((uintptr_t)out, in->w, in->h, in->time_base.num, in->time_base.den,
                                rate.num, rate.den, (int64_t)AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_INVALIDDATA;
}

static AVFilterContext *field_ctx(uint64_t raw) { return (void *)(uintptr_t)raw; }
static AVFrame *field_frame(uint64_t raw) { return (void *)(uintptr_t)raw; }

bool ff_vive_separatefields_backward(uint64_t raw, uint64_t *status)
{
    *status = (int64_t)ff_outlink_get_status(field_ctx(raw)->outputs[0]);
    return true;
}
bool ff_vive_separatefields_stop(uint64_t raw, uint64_t status)
{
    ff_inlink_set_status(field_ctx(raw)->inputs[0], (int)status);
    return true;
}
bool ff_vive_separatefields_consume(uint64_t raw, uint64_t *handle, uint64_t *code)
{
    AVFrame *frame = NULL;
    *code = (int64_t)ff_inlink_consume_frame(field_ctx(raw)->inputs[0], &frame);
    *handle = (uintptr_t)frame;
    return true;
}
bool ff_vive_separatefields_ack(uint64_t raw, uint64_t *status, uint64_t *pts)
{
    int code;
    int64_t at;
    if (!ff_inlink_acknowledge_status(field_ctx(raw)->inputs[0], &code, &at))
        return false;
    *status = (int64_t)code;
    *pts = at;
    return true;
}
bool ff_vive_separatefields_close(uint64_t raw, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(field_ctx(raw)->outputs[0], (int)status, (int64_t)pts);
    return true;
}
bool ff_vive_separatefields_wanted(uint64_t raw, uint64_t *wanted)
{
    *wanted = ff_outlink_frame_wanted(field_ctx(raw)->outputs[0]);
    return true;
}
bool ff_vive_separatefields_request(uint64_t raw)
{
    ff_inlink_request_frame(field_ctx(raw)->inputs[0]);
    return true;
}
bool ff_vive_separatefields_take(uint64_t raw, uint64_t *value)
{
    SeparateFieldsContext *s = field_ctx(raw)->priv;
    *value = (uintptr_t)s->second;
    s->second = NULL;
    return *value != 0;
}
bool ff_vive_separatefields_store(uint64_t raw, uint64_t value)
{
    SeparateFieldsContext *s = field_ctx(raw)->priv;
    s->second = field_frame(value);
    return true;
}
bool ff_vive_separatefields_clone(uint64_t raw, uint64_t *value)
{
    *value = (uintptr_t)av_frame_clone(field_frame(raw));
    return *value != 0;
}
bool ff_vive_separatefields_release(uint64_t raw)
{
    AVFrame *frame = field_frame(raw);
    av_frame_free(&frame);
    return true;
}
bool ff_vive_separatefields_send(uint64_t raw, uint64_t value, uint64_t *status)
{
    *status = (int64_t)ff_filter_frame(field_ctx(raw)->outputs[0], field_frame(value));
    return true;
}
bool ff_vive_separatefields_fields(uint64_t raw, uint64_t *flags, uint64_t *pts)
{
    AVFrame *f = field_frame(raw);
    *flags = f->flags;
    *pts = f->pts;
    return true;
}
bool ff_vive_separatefields_header(uint64_t raw, uint64_t h, uint64_t flags)
{
    AVFrame *f = field_frame(raw);
    f->height = h;
    f->flags = flags;
    return true;
}
bool ff_vive_separatefields_pts(uint64_t raw, uint64_t pts)
{
    field_frame(raw)->pts = (int64_t)pts;
    return true;
}
bool ff_vive_separatefields_row(uint64_t raw, uint64_t plane, uint64_t *base, uint64_t *stride)
{
    AVFrame *f = field_frame(raw);
    *base = (uintptr_t)f->data[plane];
    *stride = (int64_t)f->linesize[plane];
    return true;
}
bool ff_vive_separatefields_project(uint64_t job, uint64_t raw, uint64_t plane, uint64_t base, uint64_t stride)
{
    const SeparateFieldsContext *s = field_ctx(job)->priv;
    AVFrame *f = field_frame(raw);
    f->data[plane] = (uint8_t *)(uintptr_t)base;
    f->linesize[plane] = (int)stride;
    return base != 0 && (!f->buf[0] ||
           ff_vive_plane_owner(f, plane, s->width[plane], s->rows[plane], f->linesize[plane]));
}

static int activate(AVFilterContext *ctx)
{
    SeparateFieldsContext *s = ctx->priv;
    uint64_t status;
    return vive_separate_activate((uintptr_t)ctx, s->nb_planes, ctx->outputs[0]->h,
                                  AV_FRAME_FLAG_TOP_FIELD_FIRST, AV_FRAME_FLAG_INTERLACED, (int64_t)AVERROR_EOF,
                                  (int64_t)FFERROR_NOT_READY, (int64_t)AVERROR_INVALIDDATA, (int64_t)AVERROR(ENOMEM),
                                  &status) ? (int)status : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    vive_separate_uninit((uintptr_t)ctx);
}
