/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "frame_metadata.h"
#include "libavutil/intfloat.h"

typedef struct MetadataJob {
    AVFilterLink *link;
    AVFrame *frame;
    MetadataContext *options;
} MetadataJob;

static AVFilterContext *vmd_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static MetadataJob *vmd_job(uint64_t raw) { return (MetadataJob *)(uintptr_t)raw; }
static const AVDictionaryEntry *vmd_entry(uint64_t raw) { return (const AVDictionaryEntry *)(uintptr_t)raw; }

bool vmd_warn(uint64_t raw, uint64_t which)
{
    static const char *const messages[] = {
        "Metadata key must be set\n", "Missing metadata value\n", "expr option not set\n"
    };
    av_log(vmd_context(raw), AV_LOG_WARNING, "%s", messages[which]);
    return true;
}

bool vmd_parse(uint64_t raw, uint64_t *status)
{
    AVFilterContext *ctx = vmd_context(raw);
    MetadataContext *s = ctx->priv;
    int ret = av_expr_parse(&s->expr, s->expr_str, var_names, NULL, NULL, NULL, NULL, 0, ctx);
    if (ret < 0)
        av_log(ctx, AV_LOG_ERROR, "Error while parsing expression '%s'\n", s->expr_str);
    *status = ret;
    return true;
}

bool vmd_open(uint64_t raw, uint64_t stdout_file, uint64_t *status)
{
    AVFilterContext *ctx = vmd_context(raw);
    MetadataContext *s = ctx->priv;
    int ret = avio_open(&s->avio_context, stdout_file ? "pipe:1" : s->file_str, AVIO_FLAG_WRITE);
    if (ret < 0)
        av_log(ctx, AV_LOG_ERROR, "Could not open %s: %s\n", s->file_str, av_err2str(ret));
    *status = ret;
    return true;
}

bool vmd_direct(uint64_t raw)
{
    MetadataContext *s = vmd_context(raw)->priv;
    s->avio_context->direct = AVIO_FLAG_DIRECT;
    return true;
}

bool vmd_lookup(uint64_t raw, uint64_t *entry, uint64_t *present)
{
    MetadataJob *j = vmd_job(raw);
    const char *key = j->options->key;
    const AVDictionaryEntry *e = av_dict_get(j->frame->metadata, key ? key : "", NULL,
                                             key ? 0 : AV_DICT_IGNORE_SUFFIX);
    *entry = (uintptr_t)e;
    *present = e && e->value;
    return true;
}

bool vmd_next(uint64_t raw, uint64_t entry, uint64_t *next)
{
    *next = (uintptr_t)av_dict_iterate(vmd_job(raw)->frame->metadata, vmd_entry(entry));
    return true;
}

bool vmd_change(uint64_t raw, uint64_t remove)
{
    MetadataJob *j = vmd_job(raw);
    av_dict_set(&j->frame->metadata, j->options->key, remove ? NULL : j->options->value, 0);
    return true;
}

bool vmd_clear(uint64_t raw)
{
    av_dict_free(&vmd_job(raw)->frame->metadata);
    return true;
}

bool vmd_text(uint64_t raw, uint64_t entry, uint64_t op, uint64_t *yes)
{
    const char *left = vmd_entry(entry)->value, *right = vmd_job(raw)->options->value;
    return vive_metadata_text((const uint8_t *)left, strlen(left),
                              (const uint8_t *)right, strlen(right), op, yes);
}

bool vmd_numbers(uint64_t raw, uint64_t entry, uint64_t wide, uint64_t *first, uint64_t *second)
{
    const char *left = vmd_entry(entry)->value, *right = vmd_job(raw)->options->value;
    if (wide) {
        double a, b;
        if (sscanf(left, "%lf", &a) + sscanf(right, "%lf", &b) != 2)
            return false;
        *first = av_double2int(a);
        *second = av_double2int(b);
    } else {
        float a, b;
        if (sscanf(left, "%f", &a) + sscanf(right, "%f", &b) != 2)
            return false;
        *first = av_float2int(a);
        *second = av_float2int(b);
    }
    return true;
}

bool vmd_evaluate(uint64_t raw, uint64_t first, uint64_t second, uint64_t *bits)
{
    MetadataContext *s = vmd_job(raw)->options;
    s->var_values[VAR_FRAMEVAL] = s->var_values[VAR_VALUE1] = av_int2double(first);
    s->var_values[VAR_USERVAL] = s->var_values[VAR_VALUE2] = av_int2double(second);
    *bits = av_double2int(av_expr_eval(s->expr, s->var_values, NULL));
    return true;
}

static void vmd_line(MetadataJob *j, const char *fmt, ...) av_printf_format(2, 3);
static void vmd_line(MetadataJob *j, const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    if (j->options->avio_context)
        avio_vprintf(j->options->avio_context, fmt, args);
    else
        av_vlog(j->link->dst, AV_LOG_INFO, fmt, args);
    va_end(args);
}

bool vmd_header(uint64_t raw)
{
    MetadataJob *j = vmd_job(raw);
    vmd_line(j, "frame:%-4"PRId64" pts:%-7s pts_time:%s\n",
             ff_filter_link(j->link)->frame_count_out, av_ts2str(j->frame->pts),
             av_ts2timestr(j->frame->pts, &j->link->time_base));
    return true;
}

bool vmd_print_entry(uint64_t raw, uint64_t entry, uint64_t use_key)
{
    MetadataJob *j = vmd_job(raw);
    const AVDictionaryEntry *e = vmd_entry(entry);
    vmd_line(j, "%s=%s\n", use_key ? j->options->key : e->key, e->value);
    return true;
}

bool vmd_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vmd_send(uint64_t raw, uint64_t input, uint64_t *status)
{
    *status = ff_filter_frame(vmd_job(raw)->link->dst->outputs[0], (AVFrame *)(uintptr_t)input);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    MetadataContext *s = ctx->priv;
    uint64_t status;
    if (!vive_metadata_init((const uint8_t *)s->file_str, s->file_str ? strlen(s->file_str) : 0,
                            (uintptr_t)ctx, s->mode, s->function, s->key != NULL,
                            s->value != NULL, s->expr_str != NULL, s->file_str != NULL, s->direct,
                            AVERROR(EINVAL), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    MetadataContext *s = ctx->priv;
    av_expr_free(s->expr);
    s->expr = NULL;
    if (s->avio_context)
        avio_closep(&s->avio_context);
}

static int filter_frame(AVFilterLink *link, AVFrame *frame)
{
    MetadataContext *s = link->dst->priv;
    MetadataJob job = { link, frame, s };
    uint64_t status;
    if (!vive_metadata_frame((uintptr_t)&job, (uintptr_t)frame, s->mode, s->function,
                             s->key != NULL, s->value != NULL, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
