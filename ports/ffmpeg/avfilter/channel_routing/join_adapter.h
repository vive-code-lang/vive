/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "join.h"

static AVFilterContext *vjn_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static AVFrame *vjn_frame_ptr(uint64_t h) { return (AVFrame *)(uintptr_t)h; }
static size_t vjn_route_size(JoinContext *s) { return (size_t)s->ch_layout.nb_channels * 16; }
static uint32_t vjn_index(int index) { return index < 0 ? UINT32_MAX : (uint32_t)index; }

bool vjn_output_id(uint64_t ctx, uint64_t index, uint64_t *channel)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    *channel = vjn_index(av_channel_layout_channel_from_index(&s->ch_layout, index));
    return true;
}

bool vjn_resolve(uint64_t ctx, const uint8_t *text, size_t length, uint64_t at, uint64_t output, uint64_t *channel)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    const char *name = (const char *)text + at;
    *channel = vjn_index(output ? av_channel_layout_index_from_string(&s->ch_layout, name) : av_channel_from_string(name));
    return true;
}

bool vjn_error(uint64_t h, uint64_t error, uint64_t at, uint64_t arg)
{
    AVFilterContext *ctx = vjn_ctx(h);
    JoinContext *s = ctx->priv;
    char name[64];
    switch (error) {
    case 0: av_log(ctx, AV_LOG_ERROR, "Missing separator '-' in channel map '%s'\n", s->map + at); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Invalid output channel: %s.\n", s->map + at); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Multiple maps for output channel '%s'.\n", s->map + at); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "Invalid input stream index: %d.\n", (int)arg); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Invalid input channel: %s.\n", s->map + at); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "Invalid input channel index: %d\n", (int)arg); break;
    case 6:
        av_channel_name(name, sizeof(name), arg);
        av_log(ctx, AV_LOG_ERROR, "Requested channel %s is not present in input stream #%d.\n", name, (int)at);
        break;
    case 7:
        av_log(ctx, AV_LOG_ERROR, "Requested channel with index %d is not present in input stream #%d.\n",
               (int)arg, (int)at);
        break;
    case 8:
        av_channel_name(name, sizeof(name), av_channel_layout_channel_from_index(&s->ch_layout, at));
        av_log(ctx, AV_LOG_ERROR, "Could not find input channel for output channel '%s'.\n", name);
        break;
    }
    return true;
}

bool vjn_pad(uint64_t ctx, uint64_t index, uint64_t *code)
{
    AVFilterPad pad = { .type = AVMEDIA_TYPE_AUDIO, .name = av_asprintf("input%d", (int)index) };
    *code = pad.name ? ff_append_inpad_free_name(vjn_ctx(ctx), &pad) : AVERROR(ENOMEM);
    return true;
}

static av_cold int join_init(AVFilterContext *ctx)
{
    JoinContext *s = ctx->priv;
    uint64_t rc;
    s->routes = av_calloc(s->ch_layout.nb_channels, 16);
    s->buffers = av_calloc(s->ch_layout.nb_channels, sizeof(*s->buffers));
    s->input_frames = av_calloc(s->inputs, sizeof(*s->input_frames));
    if (!s->routes || !s->buffers || !s->input_frames)
        return AVERROR(ENOMEM);
    if (!vive_join_init((uintptr_t)ctx, (uint8_t *)s->map, s->map ? strlen(s->map) + 1 : 0,
                        s->routes, vjn_route_size(s), s->inputs, s->ch_layout.nb_channels,
                        sizeof(long) * CHAR_BIT, AVERROR(EINVAL), &rc))
        return AVERROR_BUG;
    return (int)(int64_t)rc;
}

bool vjn_input_width(uint64_t ctx, uint64_t stream, uint64_t *width)
{
    *width = vjn_ctx(ctx)->inputs[stream]->ch_layout.nb_channels;
    return true;
}

bool vjn_channel_id(uint64_t ctx, uint64_t stream, uint64_t index, uint64_t *id)
{
    *id = vjn_index(av_channel_layout_channel_from_index(&vjn_ctx(ctx)->inputs[stream]->ch_layout, index));
    return true;
}

bool vjn_channel_index(uint64_t ctx, uint64_t stream, uint64_t id, uint64_t *index)
{
    *index = vjn_index(av_channel_layout_index_from_channel(&vjn_ctx(ctx)->inputs[stream]->ch_layout, id));
    return true;
}

bool vjn_trace(uint64_t h, uint64_t part, uint64_t i, uint64_t stream, uint64_t index)
{
    AVFilterContext *ctx = vjn_ctx(h);
    JoinContext *s = ctx->priv;
    if (part == 0) {
        av_log(ctx, AV_LOG_VERBOSE, "mappings: ");
    } else if (part == 1) {
        char in[64], out[64];
        av_channel_name(in, sizeof(in), av_channel_layout_channel_from_index(&ctx->inputs[stream]->ch_layout, index));
        av_channel_name(out, sizeof(out), av_channel_layout_channel_from_index(&s->ch_layout, i));
        av_log(ctx, AV_LOG_VERBOSE, "%d.%s(%d) => %s(%d) ", (int)stream, in, (int)index, out, (int)i);
    } else if (part == 2) {
        av_log(ctx, AV_LOG_VERBOSE, "\n");
    } else {
        av_log(ctx, AV_LOG_WARNING, "No channels are used from input stream %d.\n", (int)i);
    }
    return true;
}

static int join_config_output(AVFilterLink *outlink)
{
    AVFilterContext *ctx = outlink->src;
    JoinContext *s = ctx->priv;
    size_t size = (size_t)ctx->nb_inputs * 16;
    uint8_t *inventory;
    uint64_t rc;
    for (unsigned i = 0; i < ctx->nb_inputs; i++) {
        const size_t n = ctx->inputs[i]->ch_layout.nb_channels;
        if (n > (SIZE_MAX - size) / sizeof(uint32_t))
            return AVERROR(ENOMEM);
        size += n * sizeof(uint32_t);
    }
    inventory = av_malloc(size);
    if (!inventory)
        return AVERROR(ENOMEM);
    bool ok = vive_join_config((uintptr_t)ctx, s->routes, vjn_route_size(s), inventory, size,
                               ctx->nb_inputs, s->ch_layout.nb_channels, AVERROR(EINVAL), &rc);
    av_free(inventory);
    return ok ? (int)(int64_t)rc : AVERROR_BUG;
}

typedef struct VJoinFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} VJoinFormats;

bool vjn_output_layout(uint64_t h, uint64_t *code)
{
    VJoinFormats *f = (VJoinFormats *)(uintptr_t)h;
    const JoinContext *s = f->ctx->priv;
    AVFilterChannelLayouts *layouts = NULL;
    int ret = ff_add_channel_layout(&layouts, &s->ch_layout);
    *code = ret < 0 ? ret : ff_channel_layouts_ref(layouts, &f->out[0]->channel_layouts);
    return true;
}

bool vjn_input_layout(uint64_t h, uint64_t i, uint64_t *code)
{
    VJoinFormats *f = (VJoinFormats *)(uintptr_t)h;
    *code = ff_channel_layouts_ref(ff_all_channel_layouts(), &f->in[i]->channel_layouts);
    return true;
}

bool vjn_planar_formats(uint64_t h, uint64_t *code)
{
    VJoinFormats *f = (VJoinFormats *)(uintptr_t)h;
    *code = ff_set_common_formats2(f->ctx, f->in, f->out, ff_planar_sample_fmts());
    return true;
}

static int join_query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    VJoinFormats cfg = { ctx, in, out };
    uint64_t rc;
    return vive_join_formats((uintptr_t)&cfg, ctx->nb_inputs, &rc) ? (int)(int64_t)rc : AVERROR_BUG;
}

bool vjn_clear_input(uint64_t ctx, uint64_t i)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    av_frame_free(&s->input_frames[i]);
    return true;
}

bool vjn_free_state(uint64_t ctx)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    av_freep(&s->routes);
    av_freep(&s->buffers);
    av_freep(&s->input_frames);
    return true;
}

static av_cold void join_uninit(AVFilterContext *ctx)
{
    JoinContext *s = ctx->priv;
    vive_join_uninit((uintptr_t)ctx, s->input_frames ? s->inputs : 0);
}

bool vjn_sample_count(uint64_t ctx, uint64_t i, uint64_t *present, uint64_t *samples)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    AVFrame *frame = s->input_frames[i];
    *present = frame != NULL;
    *samples = frame ? frame->nb_samples : 0;
    return true;
}

bool vjn_frame(uint64_t ctx, uint64_t *raw)
{
    *raw = (uintptr_t)av_frame_alloc();
    return *raw != 0;
}

bool vjn_plane_storage(uint64_t raw, uint64_t count)
{
    AVFrame *f = vjn_frame_ptr(raw);
    f->extended_data = av_calloc(count, sizeof(*f->extended_data));
    return f->extended_data != NULL;
}

bool vjn_point_plane(uint64_t ctx, uint64_t raw, uint64_t slot, uint64_t stream, uint64_t index,
                     uint64_t *stride, uint64_t *reference, uint64_t *key)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    AVFrame *f = vjn_frame_ptr(raw), *in = s->input_frames[stream];
    AVBufferRef *ref = av_frame_get_plane_buffer(in, index);
    if (!ref)
        return false;
    f->extended_data[slot] = in->extended_data[index];
    if (slot < FF_ARRAY_ELEMS(f->data))
        f->data[slot] = in->extended_data[index];
    *stride = in->linesize[0];
    *reference = (uintptr_t)ref;
    *key = (uintptr_t)ref->buffer;
    return true;
}

bool vjn_buffer_key(uint64_t ctx, uint64_t i, uint64_t *key)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    *key = (uintptr_t)s->buffers[i]->buffer;
    return true;
}

bool vjn_keep(uint64_t ctx, uint64_t i, uint64_t ref)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    s->buffers[i] = (AVBufferRef *)(uintptr_t)ref;
    return true;
}

bool vjn_ref_storage(uint64_t raw, uint64_t count)
{
    AVFrame *f = vjn_frame_ptr(raw);
    f->extended_buf = av_calloc(count, sizeof(*f->extended_buf));
    if (!f->extended_buf)
        return false;
    f->nb_extended_buf = count;
    return true;
}

bool vjn_retain(uint64_t ctx, uint64_t raw, uint64_t i)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    AVFrame *f = vjn_frame_ptr(raw);
    unsigned capacity = FF_ARRAY_ELEMS(f->buf);
    AVBufferRef **slot = i < capacity ? &f->buf[i] : &f->extended_buf[i - capacity];
    *slot = av_buffer_ref(s->buffers[i]);
    return *slot != NULL;
}

bool vjn_configure_frame(uint64_t ctx, uint64_t raw, uint64_t samples, uint64_t stride, uint64_t *code)
{
    AVFilterLink *out = vjn_ctx(ctx)->outputs[0];
    JoinContext *s = vjn_ctx(ctx)->priv;
    AVFrame *f = vjn_frame_ptr(raw);
    f->nb_samples = samples;
    f->duration = av_rescale_q(samples, (AVRational){ 1, out->sample_rate }, out->time_base);
    *code = av_channel_layout_copy(&f->ch_layout, &out->ch_layout);
    if (*code)
        return true;
    f->format = out->format;
    f->sample_rate = out->sample_rate;
    f->pts = s->input_frames[0]->pts;
    f->linesize[0] = stride;
    s->eof_pts = f->pts + f->duration;
    return true;
}

bool vjn_publish(uint64_t ctx, uint64_t raw, uint64_t *code)
{
    *code = ff_filter_frame(vjn_ctx(ctx)->outputs[0], vjn_frame_ptr(raw));
    return true;
}

bool vjn_free_frame(uint64_t raw)
{
    AVFrame *f = vjn_frame_ptr(raw);
    av_frame_free(&f);
    return true;
}

bool vjn_queued(uint64_t ctx, uint64_t i, uint64_t *n)
{
    *n = ff_inlink_queued_samples(vjn_ctx(ctx)->inputs[i]);
    return true;
}

bool vjn_finish(uint64_t ctx)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    ff_outlink_set_status(vjn_ctx(ctx)->outputs[0], AVERROR_EOF, s->eof_pts);
    return true;
}

bool vjn_back_status(uint64_t ctx, uint64_t *code)
{
    *code = ff_outlink_get_status(vjn_ctx(ctx)->outputs[0]);
    return true;
}

bool vjn_stop_input(uint64_t ctx, uint64_t i, uint64_t code)
{
    ff_inlink_set_status(vjn_ctx(ctx)->inputs[i], (int)(int64_t)code);
    return true;
}

bool vjn_consume(uint64_t h, uint64_t i, uint64_t samples, uint64_t *code)
{
    AVFilterContext *ctx = vjn_ctx(h);
    JoinContext *s = ctx->priv;
    *code = samples ? ff_inlink_consume_samples(ctx->inputs[i], samples, samples, &s->input_frames[i])
                    : ff_inlink_consume_frame(ctx->inputs[i], &s->input_frames[i]);
    return true;
}

bool vjn_ack(uint64_t ctx, uint64_t i, uint64_t *code)
{
    int status;
    int64_t pts;
    *code = ff_inlink_acknowledge_status(vjn_ctx(ctx)->inputs[i], &status, &pts) ? status : 0;
    return true;
}

bool vjn_mark_end(uint64_t ctx)
{
    JoinContext *s = vjn_ctx(ctx)->priv;
    s->eof = 1;
    return true;
}

bool vjn_wanted(uint64_t ctx, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(vjn_ctx(ctx)->outputs[0]);
    return true;
}

bool vjn_request(uint64_t ctx, uint64_t i)
{
    ff_inlink_request_frame(vjn_ctx(ctx)->inputs[i]);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    JoinContext *s = ctx->priv;
    uint64_t rc;
    return vive_join_activate((uintptr_t)ctx, s->routes, vjn_route_size(s), ctx->nb_inputs,
                              s->ch_layout.nb_channels, AV_NUM_DATA_POINTERS, s->eof, AVERROR_EOF,
                              AVERROR(ENOMEM), AVERROR(EINVAL), &rc) ? (int)(int64_t)rc : AVERROR_BUG;
}
