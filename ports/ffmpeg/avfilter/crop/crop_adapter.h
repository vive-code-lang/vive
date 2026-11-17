/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* In libavfilter/vf_crop.c, after CropContext and the original AVExpr names. */
#ifndef VIVE_CROP_ROOTS
#define VIVE_CROP_ROOTS <vive_crop.h>
#endif
#include VIVE_CROP_ROOTS
#include "libavutil/intfloat.h"
#ifndef VIVE_PLANE_ROWS
#define VIVE_PLANE_ROWS vive_crop_rows_within
#endif
#include <vive_filter_planes.h>

bool ff_vive_crop_begin(uint64_t handle, uint64_t hsub, uint64_t vsub)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)handle;
    CropContext *s = link->dst->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(link->format);
    double *v = s->var_values;
    v[VAR_IN_W] = v[VAR_IW] = link->dst->inputs[0]->w;
    v[VAR_IN_H] = v[VAR_IH] = link->dst->inputs[0]->h;
    v[VAR_A] = (float)link->w / link->h;
    v[VAR_SAR] = link->sample_aspect_ratio.num ? av_q2d(link->sample_aspect_ratio) : 1;
    v[VAR_DAR] = v[VAR_A] * v[VAR_SAR];
    v[VAR_HSUB] = 1 << desc->log2_chroma_w;
    v[VAR_VSUB] = 1 << desc->log2_chroma_h;
    v[VAR_X] = v[VAR_Y] = v[VAR_T] = NAN;
    v[VAR_OUT_W] = v[VAR_OW] = v[VAR_OUT_H] = v[VAR_OH] = NAN;
    v[VAR_N] = 0;
    av_image_fill_max_pixsteps(s->max_step, NULL, desc);
    s->hsub = hsub;
    s->vsub = vsub;
    return true;
}

bool ff_vive_crop_size_expr(uint64_t handle, uint64_t axis, uint64_t *bits, uint64_t *code)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)handle;
    CropContext *s = ctx->priv;
    const char *expr = axis ? s->h_expr : s->w_expr;
    double value = NAN;
    int ret = expr ? av_expr_parse_and_eval(&value, expr, var_names, s->var_values,
                                            NULL, NULL, NULL, NULL, NULL, 0, ctx) : AVERROR(EINVAL);
    if (ret >= 0) {
        if (axis) s->var_values[VAR_OUT_H] = s->var_values[VAR_OH] = value;
        else      s->var_values[VAR_OUT_W] = s->var_values[VAR_OW] = value;
    }
    *bits = av_double2int(value);
    *code = (int64_t)ret;
    return true;
}

bool ff_vive_crop_lrint(uint64_t bits, uint64_t *value)
{
    *value = (int64_t)lrint(av_int2double(bits));
    return true;
}

bool ff_vive_crop_set_size(uint64_t handle, uint64_t axis, uint64_t value)
{
    CropContext *s = ((AVFilterContext *)(uintptr_t)handle)->priv;
    if (axis) s->h = (int)(int64_t)value;
    else      s->w = (int)(int64_t)value;
    return true;
}

static AVExpr **crop_expr(CropContext *s, uint64_t axis)
{
    return axis ? &s->y_pexpr : &s->x_pexpr;
}

bool ff_vive_crop_take_expr(uint64_t handle, uint64_t axis, uint64_t *raw)
{
    AVExpr **slot = crop_expr(((AVFilterContext *)(uintptr_t)handle)->priv, axis);
    *raw = (uintptr_t)*slot;
    *slot = NULL;
    return true;
}

bool ff_vive_crop_free_expr(uint64_t raw)
{
    av_expr_free((AVExpr *)(uintptr_t)raw);
    return true;
}

bool ff_vive_crop_parse(uint64_t handle, uint64_t axis, uint64_t *raw, uint64_t *code)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)handle;
    CropContext *s = ctx->priv;
    AVExpr *expr = NULL;
    const char *text = axis ? s->y_expr : s->x_expr;
    *code = text ? (int64_t)av_expr_parse(&expr, text, var_names, NULL, NULL, NULL, NULL, 0, ctx) : AVERROR(EINVAL);
    *raw = (uintptr_t)expr;
    return true;
}

bool ff_vive_crop_put_expr(uint64_t handle, uint64_t axis, uint64_t raw)
{
    *crop_expr(((AVFilterContext *)(uintptr_t)handle)->priv, axis) = (AVExpr *)(uintptr_t)raw;
    return true;
}

bool ff_vive_crop_sar(uint64_t handle, uint64_t n, uint64_t d)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)handle;
    CropContext *s = link->dst->priv;
    s->out_sar = (AVRational){(int)(int64_t)n, (int)(int64_t)d};
    av_log(link->dst, AV_LOG_VERBOSE, "w:%d h:%d sar:%d/%d -> w:%d h:%d sar:%d/%d\n",
           link->w, link->h, link->sample_aspect_ratio.num, link->sample_aspect_ratio.den,
           s->w, s->h, s->out_sar.num, s->out_sar.den);
    return true;
}

bool ff_vive_crop_xy(uint64_t handle, uint64_t x, uint64_t y)
{
    CropContext *s = ((AVFilterContext *)(uintptr_t)handle)->priv;
    s->x = (int)(int64_t)x;
    s->y = (int)(int64_t)y;
    return true;
}

bool ff_vive_crop_report(uint64_t handle, uint64_t reason)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)handle;
    CropContext *s = ctx->priv;
    const char *w = s->w_expr ? s->w_expr : "(null)", *h = s->h_expr ? s->h_expr : "(null)";
    if (reason < 2)
        av_log(ctx, AV_LOG_ERROR, "Error when evaluating the expression '%s'\n", reason ? h : w);
    else if (reason == 2)
        av_log(ctx, AV_LOG_ERROR, "Too big value or invalid expression for out_w/ow or out_h/oh. "
               "Maybe the expression for out_w:'%s' or for out_h:'%s' is self-referencing.\n", w, h);
    else
        av_log(ctx, AV_LOG_ERROR, "Invalid too big or non positive size for width '%d' or height '%d'\n", s->w, s->h);
    return true;
}

bool ff_vive_crop_frame_vars(uint64_t handle, uint64_t raw)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)handle;
    CropContext *s = link->dst->priv;
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    s->var_values[VAR_N] = ff_filter_link(link)->frame_count_out;
    s->var_values[VAR_T] = frame->pts == AV_NOPTS_VALUE ? NAN : frame->pts * av_q2d(link->time_base);
    return true;
}

bool ff_vive_crop_position_expr(uint64_t handle, uint64_t axis, uint64_t *bits)
{
    CropContext *s = ((AVFilterContext *)(uintptr_t)handle)->priv;
    AVExpr *expr = *crop_expr(s, axis);
    if (!expr)
        return false;
    double value = av_expr_eval(expr, s->var_values, NULL);
    s->var_values[axis ? VAR_Y : VAR_X] = value;
    *bits = av_double2int(value);
    return true;
}

bool ff_vive_crop_trace(uint64_t handle)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)handle;
    CropContext *s = ctx->priv;
    av_log(ctx, AV_LOG_TRACE, "n:%d t:%f x:%d y:%d x+w:%d y+h:%d\n",
           (int)s->var_values[VAR_N], s->var_values[VAR_T], s->x, s->y, s->x + s->w, s->y + s->h);
    return true;
}

bool ff_vive_crop_hw(uint64_t raw, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    AVFrame *f = (AVFrame *)(uintptr_t)raw;
    uint64_t left, right, top, bottom;
    if (!vive_crop_margins(f->height, f->crop_top, f->crop_bottom, y, h, &top, &bottom) ||
        !vive_crop_margins(f->width, f->crop_left, f->crop_right, x, w, &left, &right))
        return false;
    f->crop_left = left;
    f->crop_right = right;
    f->crop_top = top;
    f->crop_bottom = bottom;
    return true;
}

bool ff_vive_crop_dimensions(uint64_t raw, uint64_t w, uint64_t h)
{
    AVFrame *f = (AVFrame *)(uintptr_t)raw;
    f->width = w;
    f->height = h;
    return true;
}

bool ff_vive_crop_plane(uint64_t handle, uint64_t raw, uint64_t index, uint64_t x, uint64_t y, uint64_t pal)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)handle;
    const CropContext *s = ctx->priv;
    AVFrame *f = (AVFrame *)(uintptr_t)raw;
    uint64_t low = 0, high = 0, next;
    AVBufferRef *buf = av_frame_get_plane_buffer(f, index);
    if (buf) {
        low = (uintptr_t)buf->data;
        high = low + buf->size - 1;
    }
    if (!vive_crop_pointer(index, x, y, s->hsub, s->vsub, pal, s->max_step[index],
                           f->linesize[index], (uintptr_t)f->data[index], low, high, f->width, f->height, &next)) {
        const AVFilterLink *in = ctx->inputs[0];
        buf = ff_vive_image_plane_owner(f, index, in->w, in->h);
        if (!buf || !vive_crop_pointer(index, x, y, s->hsub, s->vsub, pal, s->max_step[index],
                                      f->linesize[index], (uintptr_t)f->data[index], (uintptr_t)buf->data,
                                      (uintptr_t)buf->data + buf->size - 1, f->width, f->height, &next))
            return false;
    }
    f->data[index] = (uint8_t *)(uintptr_t)next;
    return true;
}

bool ff_vive_crop_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_crop_send(uint64_t handle, uint64_t raw, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)handle;
    *status = (int64_t)ff_filter_frame(link->dst->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    uint64_t reject;
    if (!vive_crop_query(AV_PIX_FMT_FLAG_BITSTREAM, FF_PIX_FMT_FLAG_SW_FLAT_SUB, &reject))
        return AVERROR_BUG;
    return ff_set_common_formats2(ctx, in, out, ff_formats_pixdesc_filter(0, reject));
}

static av_cold void uninit(AVFilterContext *ctx)
{
    uint64_t cleared;
    vive_crop_clear((uintptr_t)ctx, &cleared);
}

static int config_input(AVFilterLink *link)
{
    AVFilterContext *ctx = link->dst;
    CropContext *s = ctx->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(link->format);
    uint64_t status;
    return vive_crop_config((uintptr_t)ctx, (uintptr_t)link, link->w, link->h, s->w, s->h,
                            link->sample_aspect_ratio.num, link->sample_aspect_ratio.den, desc->log2_chroma_w,
                            desc->log2_chroma_h, desc->flags & AV_PIX_FMT_FLAG_HWACCEL, s->exact, s->keep_aspect,
                            (int64_t)AVERROR(EINVAL), &status) ? (int)status : AVERROR_BUG;
}

static int config_output(AVFilterLink *link)
{
    CropContext *s = link->src->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(link->format);
    uint64_t w, h;
    if (!vive_crop_link(desc->flags & AV_PIX_FMT_FLAG_HWACCEL, link->w, link->h, s->w, s->h, &w, &h))
        return AVERROR_BUG;
    link->w = w;
    link->h = h;
    link->sample_aspect_ratio = s->out_sar;
    return 0;
}

static int filter_frame(AVFilterLink *link, AVFrame *frame)
{
    CropContext *s = link->dst->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(link->format);
    uint64_t status;
    return vive_crop_frame((uintptr_t)link, (uintptr_t)link->dst, (uintptr_t)frame, link->w, link->h, s->w, s->h,
                           s->x, s->y, s->hsub, s->vsub, s->exact, desc->flags & AV_PIX_FMT_FLAG_HWACCEL,
                           desc->flags & AV_PIX_FMT_FLAG_PAL, (int64_t)AVERROR(EINVAL), &status) ? (int)status : AVERROR_BUG;
}

typedef struct CropCommand {
    AVFilterContext *ctx;
    const char *cmd, *args;
} CropCommand;

bool ff_vive_crop_option(uint64_t handle, uint64_t *code)
{
    CropCommand *job = (CropCommand *)(uintptr_t)handle;
    *code = (int64_t)av_opt_set(job->ctx->priv, job->cmd, job->args, 0);
    return true;
}

bool ff_vive_crop_reconfigure(uint64_t handle, uint64_t side, uint64_t *code)
{
    AVFilterContext *ctx = ((CropCommand *)(uintptr_t)handle)->ctx;
    *code = (int64_t)(side ? config_output(ctx->outputs[0]) : config_input(ctx->inputs[0]));
    return true;
}

bool ff_vive_crop_restore(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    CropContext *s = ((CropCommand *)(uintptr_t)handle)->ctx->priv;
    s->x = (int)(int64_t)x;
    s->y = (int)(int64_t)y;
    s->w = (int)(int64_t)w;
    s->h = (int)(int64_t)h;
    return true;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args, char *res, int res_len, int flags)
{
    CropContext *s = ctx->priv;
    CropCommand job = { ctx, cmd, args };
    uint64_t status;
    return vive_crop_command((uintptr_t)&job, (const uint8_t *)cmd, strlen(cmd), s->x, s->y, s->w, s->h,
                             (int64_t)AVERROR(ENOSYS), &status) ? (int)status : AVERROR_BUG;
}
