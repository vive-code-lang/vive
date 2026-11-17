/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Copyright (c) 2011 Nicolas George <nicolas.george@normalesup.org> */
/* Parts derived from FFmpeg amerge, Copyright (c) 2011 Nicolas George. */
#include "merge.h"

/* FFmpeg owns the nontrivial members of AVChannelLayout and AVFrame. Each
 * callback lends one stack object to Surface for the duration of the call. */
typedef struct VMALayouts {
    AVFilterContext *ctx;
    AVChannelLayout out;
    uint8_t ids[SWR_CH_MAX];
} VMALayouts;

typedef struct VMABatch {
    AVFilterContext *ctx;
    AVFrame *inputs[SWR_CH_MAX];
} VMABatch;

static VMALayouts *vma_layouts(uint64_t job) { return (VMALayouts *)(uintptr_t)job; }
static VMABatch *vma_batch(uint64_t job) { return (VMABatch *)(uintptr_t)job; }
static AVFrame *vma_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

static bool vma_ok(int status, uint64_t *why)
{
    if (status < 0)
        *why = (uint64_t)(int64_t)status;
    return status >= 0;
}

bool vma_alloc_inputs(uint64_t job, uint64_t *why)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)job;
    AMergeContext *s = ctx->priv;
    s->in = av_calloc(s->nb_inputs, sizeof(*s->in));
    return vma_ok(s->in ? 0 : AVERROR(ENOMEM), why);
}

bool vma_append_input(uint64_t job, uint64_t index, uint64_t *why)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)job;
    AVFilterPad pad = { .name = av_asprintf("in%d", (int)index), .type = AVMEDIA_TYPE_AUDIO };
    return vma_ok(pad.name ? ff_append_inpad_free_name(ctx, &pad) : AVERROR(ENOMEM), why);
}

static int init(AVFilterContext *ctx)
{
    AMergeContext *s = ctx->priv;
    uint64_t status;
    return vive_amerge_init((uintptr_t)ctx, s->nb_inputs, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

bool vma_query_input(uint64_t job, uint64_t i, uint64_t *channels, uint64_t *why)
{
    AVFilterContext *ctx = vma_layouts(job)->ctx;
    AMergeContext *s = ctx->priv;
    AVFilterChannelLayouts *list = ctx->inputs[i]->incfg.channel_layouts;
    if (!list || !list->nb_channel_layouts) {
        av_log(ctx, AV_LOG_WARNING, "No channel layout for input %d\n", (int)i + 1);
        return vma_ok(AVERROR(EAGAIN), why);
    }
    if (list->nb_channel_layouts > 1) {
        char buf[256];
        av_channel_layout_describe(INLAYOUT(ctx, i), buf, sizeof(buf));
        av_log(ctx, AV_LOG_INFO, "Using \"%s\" for input %d\n", buf, (int)i + 1);
    }
    *channels = s->in[i].nb_ch = INLAYOUT(ctx, i)->nb_channels;
    return true;
}

bool vma_too_many(uint64_t job, uint64_t *why)
{
    av_log(vma_layouts(job)->ctx, AV_LOG_ERROR, "Too many channels (max %d)\n", SWR_CH_MAX);
    *why = (uint64_t)(int64_t)AVERROR(EINVAL);
    return true;
}

bool vma_custom_layout(uint64_t job, uint64_t total, uint64_t *why)
{
    return vma_ok(av_channel_layout_custom_init(&vma_layouts(job)->out, total), why);
}

bool vma_input_width(uint64_t job, uint64_t i, uint64_t *channels)
{
    AMergeContext *s = vma_layouts(job)->ctx->priv;
    *channels = s->in[i].nb_ch;
    return true;
}

bool vma_add_channel(uint64_t job, uint64_t i, uint64_t ch, uint64_t flat)
{
    VMALayouts *q = vma_layouts(job);
    const AVChannelLayout *src = INLAYOUT(q->ctx, i);
    enum AVChannel id = av_channel_layout_channel_from_index(src, ch);
    q->ids[flat] = (unsigned)id < 64 ? id : UINT8_MAX;
    if (src->order == AV_CHANNEL_ORDER_CUSTOM)
        q->out.u.map[flat] = src->u.map[ch];
    else
        q->out.u.map[flat].id = id == AV_CHAN_NONE ? AV_CHAN_UNKNOWN : id;
    return true;
}

bool vma_plan(uint64_t job, uint64_t total, uint64_t mode, uint64_t *layout, uint64_t *mask)
{
    VMALayouts *q = vma_layouts(job);
    AMergeContext *s = q->ctx->priv;
    return vive_amerge_routes(q->ids, total, s->route, total, mode, layout, mask);
}

bool vma_native_layout(uint64_t job, uint64_t mask, uint64_t *why)
{
    AVChannelLayout *out = &vma_layouts(job)->out;
    av_channel_layout_uninit(out);
    return vma_ok(av_channel_layout_from_mask(out, mask), why);
}

bool vma_default_layout(uint64_t job, uint64_t total, uint64_t *known)
{
    VMALayouts *q = vma_layouts(job);
    av_log(q->ctx, AV_LOG_WARNING, "Input channel layouts overlap: "
           "output layout will be determined by the number of distinct input channels\n");
    av_channel_layout_uninit(&q->out);
    av_channel_layout_default(&q->out, total);
    *known = KNOWN(&q->out);
    return true;
}

bool vma_unspecified_layout(uint64_t job, uint64_t total)
{
    AVChannelLayout *out = &vma_layouts(job)->out;
    av_channel_layout_uninit(out);
    out->order = AV_CHANNEL_ORDER_UNSPEC;
    out->nb_channels = total;
    return true;
}

bool vma_canonical_layout(uint64_t job, uint64_t *why)
{
    return vma_ok(av_channel_layout_retype(&vma_layouts(job)->out, 0, AV_CHANNEL_LAYOUT_RETYPE_FLAG_CANONICAL), why);
}

bool vma_set_formats(uint64_t job, uint64_t *why)
{
    static const enum AVSampleFormat packed[] = {
        AV_SAMPLE_FMT_U8, AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S32,
        AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_DBL, AV_SAMPLE_FMT_NONE
    };
    return vma_ok(ff_set_sample_formats_from_list(vma_layouts(job)->ctx, packed), why);
}

static int vma_set_layout(const AVChannelLayout *layout, AVFilterChannelLayouts **dst)
{
    AVFilterChannelLayouts *list = NULL;
    int ret = ff_add_channel_layout(&list, layout);
    return ret < 0 ? ret : ff_channel_layouts_ref(list, dst);
}

bool vma_set_input(uint64_t job, uint64_t i, uint64_t *why)
{
    AVFilterContext *ctx = vma_layouts(job)->ctx;
    return vma_ok(vma_set_layout(INLAYOUT(ctx, i), &ctx->inputs[i]->outcfg.channel_layouts), why);
}

bool vma_set_output(uint64_t job, uint64_t *why)
{
    VMALayouts *q = vma_layouts(job);
    int ret = vma_set_layout(&q->out, &q->ctx->outputs[0]->incfg.channel_layouts);
    return vma_ok(ret < 0 ? ret : ff_set_common_all_samplerates(q->ctx), why);
}

static int query_formats(AVFilterContext *ctx)
{
    AMergeContext *s = ctx->priv;
    VMALayouts job = { .ctx = ctx };
    uint64_t status;
    int ret = vive_amerge_query((uintptr_t)&job, ctx->nb_inputs, s->layout_mode, &status)
              ? (int)(int64_t)status : AVERROR_BUG;
    av_channel_layout_uninit(&job.out);
    return ret;
}

typedef struct VMAConfig {
    AVFilterLink *out;
    AVBPrint description;
} VMAConfig;

bool vma_use_clock(uint64_t job, uint64_t index)
{
    VMAConfig *c = (VMAConfig *)(uintptr_t)job;
    AMergeContext *s = c->out->src->priv;
    s->bps = av_get_bytes_per_sample(c->out->format);
    c->out->time_base = c->out->src->inputs[index]->time_base;
    return true;
}

bool vma_describe_input(uint64_t job, uint64_t i)
{
    VMAConfig *c = (VMAConfig *)(uintptr_t)job;
    av_bprintf(&c->description, "%sin%d:", i ? " + " : "", (int)i);
    av_channel_layout_describe_bprint(&c->out->src->inputs[i]->ch_layout, &c->description);
    return true;
}

bool vma_describe_output(uint64_t job)
{
    VMAConfig *c = (VMAConfig *)(uintptr_t)job;
    av_bprintf(&c->description, " -> out:");
    av_channel_layout_describe_bprint(&c->out->ch_layout, &c->description);
    av_log(c->out->src, AV_LOG_VERBOSE, "%s\n", c->description.str);
    return true;
}

static int config_output(AVFilterLink *out)
{
    VMAConfig job = { .out = out };
    av_bprint_init(&job.description, 0, AV_BPRINT_SIZE_AUTOMATIC);
    return vive_amerge_config((uintptr_t)&job, out->src->nb_inputs) ? 0 : AVERROR_BUG;
}

bool vma_downstream(uint64_t job, uint64_t *status)
{
    *status = (uint64_t)(int64_t)ff_outlink_get_status(vma_batch(job)->ctx->outputs[0]);
    return true;
}

bool vma_stop(uint64_t job, uint64_t i, uint64_t status)
{
    ff_inlink_set_status(vma_batch(job)->ctx->inputs[i], (int)(int64_t)status);
    return true;
}

bool vma_queued(uint64_t job, uint64_t i, uint64_t *samples)
{
    *samples = ff_inlink_queued_samples(vma_batch(job)->ctx->inputs[i]);
    return true;
}

bool vma_consume(uint64_t job, uint64_t i, uint64_t samples, uint64_t *why)
{
    VMABatch *b = vma_batch(job);
    return vma_ok(ff_inlink_consume_samples(b->ctx->inputs[i], samples, samples, &b->inputs[i]), why);
}

bool vma_allocate_frame(uint64_t job, uint64_t samples, uint64_t clock, uint64_t *raw, uint64_t *why)
{
    VMABatch *b = vma_batch(job);
    AVFilterLink *out = b->ctx->outputs[0];
    AVFrame *frame = ff_get_audio_buffer(out, samples);
    if (!frame)
        return vma_ok(AVERROR(ENOMEM), why);
    frame->pts = b->inputs[clock]->pts;
    frame->nb_samples = samples;
    frame->duration = av_rescale_q(samples, av_make_q(1, out->sample_rate), out->time_base);
    *raw = (uintptr_t)frame;
    return true;
}

bool vma_frame_layout(uint64_t job, uint64_t raw, uint64_t *why)
{
    AVFilterLink *out = vma_batch(job)->ctx->outputs[0];
    return vma_ok(av_channel_layout_copy(&vma_frame(raw)->ch_layout, &out->ch_layout), why);
}

bool vma_copy_input(uint64_t job, uint64_t raw, uint64_t i, uint64_t offset, uint64_t *width, uint64_t *why)
{
    VMABatch *b = vma_batch(job);
    AMergeContext *s = b->ctx->priv;
    AVFrame *out = vma_frame(raw);
    size_t bytes = (size_t)s->bps * out->nb_samples;
    int src_ch = s->in[i].nb_ch, dst_ch = out->ch_layout.nb_channels;
    *width = src_ch;
    return vma_ok(vive_amerge_samples(b->inputs[i]->data[0], bytes * src_ch,
                                      out->data[0], bytes * dst_ch, s->route + offset,
                                      src_ch, dst_ch, s->bps) ? 0 : AVERROR_BUG, why);
}

bool vma_release_input(uint64_t job, uint64_t i)
{
    av_frame_free(&vma_batch(job)->inputs[i]);
    return true;
}

bool vma_release_output(uint64_t raw)
{
    AVFrame *frame = vma_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vma_send_output(uint64_t job, uint64_t raw, uint64_t *why)
{
    *why = (uint64_t)(int64_t)ff_filter_frame(vma_batch(job)->ctx->outputs[0], vma_frame(raw));
    return true;
}

bool vma_acknowledge(uint64_t job, uint64_t i, uint64_t *status, uint64_t *pts)
{
    int code;
    int64_t time;
    if (!ff_inlink_acknowledge_status(vma_batch(job)->ctx->inputs[i], &code, &time))
        return false;
    *status = (uint64_t)(int64_t)code;
    *pts = (uint64_t)time;
    return true;
}

bool vma_publish(uint64_t job, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(vma_batch(job)->ctx->outputs[0], (int)(int64_t)status, (int64_t)pts);
    return true;
}

bool vma_wanted(uint64_t job)
{
    return ff_outlink_frame_wanted(vma_batch(job)->ctx->outputs[0]);
}

bool vma_request(uint64_t job, uint64_t i)
{
    ff_inlink_request_frame(vma_batch(job)->ctx->inputs[i]);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    VMABatch job = { .ctx = ctx };
    uint64_t status;
    return vive_amerge_activate((uintptr_t)&job, ctx->nb_inputs, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
