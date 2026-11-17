/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "split.h"

/* The temporary layout, pad descriptor and negotiated lists are borrowed by
 * the Surface callback for the duration of the FFmpeg call. */
typedef struct SplitCall {
    AVFilterContext *ctx;
    AVChannelLayout layout;
    AVFilterPad pad;
    AVFilterFormatsConfig **inputs, **outputs;
} SplitCall;

static SplitCall *split_call(uint64_t key)
{
    return (SplitCall *)(uintptr_t)key;
}

static ChannelSplitContext *split_private(uint64_t key)
{
    return split_call(key)->ctx->priv;
}

static AVFrame *split_frame(uint64_t raw)
{
    return (AVFrame *)(uintptr_t)raw;
}

static bool split_result(int result, uint64_t *why)
{
    if (result < 0)
        *why = (uint64_t)(int64_t)result;
    return result >= 0;
}

bool vcs_copy_selection(uint64_t key, uint64_t *count, uint64_t *why)
{
    AVChannelLayout *layout = &split_call(key)->layout;
    int ret = av_channel_layout_copy(layout, &split_private(key)->channel_layout);
    *count = layout->nb_channels;
    return split_result(ret, why);
}

bool vcs_parse_selection(uint64_t key, uint64_t *count, uint64_t *why)
{
    AVChannelLayout *layout = &split_call(key)->layout;
    int ret = av_channel_layout_from_string(layout, split_private(key)->channels_str);
    *count = layout->nb_channels;
    return split_result(ret, why);
}

bool vcs_allocate_map(uint64_t key, uint64_t count)
{
    ChannelSplitContext *s = split_private(key);
    s->map = av_calloc(count, sizeof(*s->map));
    return s->map != NULL;
}

bool vcs_selected_channel(uint64_t key, uint64_t slot, uint64_t *channel)
{
    *channel = av_channel_layout_channel_from_index(&split_call(key)->layout, slot);
    return true;
}

bool vcs_create_pad(uint64_t key, uint64_t channel)
{
    AVFilterPad *pad = &split_call(key)->pad;
    char name[64];
    av_channel_name(name, sizeof(name), (enum AVChannel)channel);
    *pad = (AVFilterPad){ .name = av_strdup(name), .type = AVMEDIA_TYPE_AUDIO,
                          .flags = AVFILTERPAD_FLAG_FREE_NAME };
    return pad->name != NULL;
}

bool vcs_input_index(uint64_t key, uint64_t channel, uint64_t *index, uint64_t *why)
{
    int ret = av_channel_layout_index_from_channel(&split_private(key)->channel_layout, channel);
    if (!split_result(ret, why))
        return false;
    *index = ret;
    return true;
}

bool vcs_missing_channel(uint64_t key)
{
    SplitCall *call = split_call(key);
    char layout[128];
    av_channel_layout_describe(&split_private(key)->channel_layout, layout, sizeof(layout));
    av_log(call->ctx, AV_LOG_ERROR, "Channel name '%s' not present in channel layout '%s'.\n",
           call->pad.name, layout);
    av_freep(&call->pad.name);
    return true;
}

bool vcs_append_pad(uint64_t key, uint64_t slot, uint64_t index, uint64_t *why)
{
    SplitCall *call = split_call(key);
    split_private(key)->map[slot] = index;
    return split_result(ff_append_outpad(call->ctx, &call->pad), why);
}

bool vcs_clear_selection(uint64_t key)
{
    av_channel_layout_uninit(&split_call(key)->layout);
    return true;
}

bool vcs_clear_input_layout(uint64_t key)
{
    av_channel_layout_uninit(&split_private(key)->channel_layout);
    return true;
}

bool vcs_clear_map(uint64_t key)
{
    av_freep(&split_private(key)->map);
    return true;
}

bool vcs_planar_formats(uint64_t key, uint64_t *why)
{
    SplitCall *call = split_call(key);
    return split_result(ff_set_common_formats2(call->ctx, call->inputs, call->outputs,
                                              ff_planar_sample_fmts()), why);
}

static int split_publish(AVFilterFormatsConfig *config, const AVChannelLayout *layout)
{
    AVFilterChannelLayouts *list = NULL;
    int ret = ff_add_channel_layout(&list, layout);
    return ret < 0 ? ret : ff_channel_layouts_ref(list, &config->channel_layouts);
}

bool vcs_publish_input(uint64_t key, uint64_t *why)
{
    return split_result(split_publish(split_call(key)->inputs[0], &split_private(key)->channel_layout), why);
}

bool vcs_mapped_channel(uint64_t key, uint64_t slot, uint64_t *channel)
{
    ChannelSplitContext *s = split_private(key);
    *channel = av_channel_layout_channel_from_index(&s->channel_layout, s->map[slot]);
    return true;
}

bool vcs_custom_layout(uint64_t key, uint64_t count, uint64_t *why)
{
    return split_result(av_channel_layout_custom_init(&split_call(key)->layout, count), why);
}

bool vcs_set_channel(uint64_t key, uint64_t slot, uint64_t channel)
{
    split_call(key)->layout.u.map[slot].id = (enum AVChannel)channel;
    return true;
}

bool vcs_canonical_layout(uint64_t key, uint64_t *why)
{
    return split_result(av_channel_layout_retype(&split_call(key)->layout, 0,
                                                AV_CHANNEL_LAYOUT_RETYPE_FLAG_CANONICAL), why);
}

bool vcs_publish_output(uint64_t key, uint64_t slot, uint64_t *why)
{
    SplitCall *call = split_call(key);
    return split_result(split_publish(call->outputs[slot], &call->layout), why);
}

static AVFilterContext *split_graph(uint64_t key)
{
    return (AVFilterContext *)(uintptr_t)key;
}

bool vcs_get_output_status(uint64_t key, uint64_t slot, uint64_t *code)
{
    *code = ff_outlink_get_status(split_graph(key)->outputs[slot]);
    return true;
}

bool vcs_stop_input(uint64_t key, uint64_t code)
{
    ff_inlink_set_status(split_graph(key)->inputs[0], (int)(int64_t)code);
    return true;
}

bool vcs_consume(uint64_t key, uint64_t *raw, uint64_t *why)
{
    AVFrame *frame = NULL;
    int ret = ff_inlink_consume_frame(split_graph(key)->inputs[0], &frame);
    if (!split_result(ret, why))
        return false;
    *raw = (uintptr_t)frame;
    return true;
}

bool vcs_clone(uint64_t source, uint64_t *raw)
{
    *raw = (uintptr_t)av_frame_clone(split_frame(source));
    return *raw != 0;
}

bool vcs_select_plane(uint64_t key, uint64_t slot, uint64_t raw)
{
    AVFrame *frame = split_frame(raw);
    ChannelSplitContext *s = split_graph(key)->priv;
    frame->data[0] = frame->extended_data[0] = frame->extended_data[s->map[slot]];
    return true;
}

bool vcs_copy_output_layout(uint64_t key, uint64_t slot, uint64_t raw, uint64_t *why)
{
    return split_result(av_channel_layout_copy(&split_frame(raw)->ch_layout,
                                              &split_graph(key)->outputs[slot]->ch_layout), why);
}

bool vcs_free_frame(uint64_t raw)
{
    AVFrame *frame = split_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vcs_send_frame(uint64_t key, uint64_t slot, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(split_graph(key)->outputs[slot], split_frame(raw));
    return true;
}

bool vcs_input_status(uint64_t key, uint64_t *code, uint64_t *pts)
{
    int status;
    int64_t timestamp;
    if (!ff_inlink_acknowledge_status(split_graph(key)->inputs[0], &status, &timestamp))
        return false;
    *code = status;
    *pts = timestamp;
    return true;
}

bool vcs_set_output_status(uint64_t key, uint64_t slot, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(split_graph(key)->outputs[slot], (int)(int64_t)code, (int64_t)pts);
    return true;
}

bool vcs_wanted(uint64_t key, uint64_t slot)
{
    return ff_outlink_frame_wanted(split_graph(key)->outputs[slot]);
}

bool vcs_request_input(uint64_t key)
{
    ff_inlink_request_frame(split_graph(key)->inputs[0]);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    SplitCall call = { .ctx = ctx };
    const char *channels = ((ChannelSplitContext *)ctx->priv)->channels_str;
    uint64_t status;
    if (!vive_channelsplit_init((uintptr_t)&call, (const uint8_t *)channels, strlen(channels),
                                AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    SplitCall call = { .ctx = ctx };
    vive_channelsplit_uninit((uintptr_t)&call);
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **cfg_in,
                         AVFilterFormatsConfig **cfg_out)
{
    SplitCall call = { .ctx = (AVFilterContext *)ctx, .inputs = cfg_in, .outputs = cfg_out };
    uint64_t status;
    if (!vive_channelsplit_formats((uintptr_t)&call, ctx->nb_outputs, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static int activate(AVFilterContext *ctx)
{
    uint64_t status;
    if (!vive_channelsplit_activate((uintptr_t)ctx, ctx->nb_outputs, AVERROR(ENOMEM),
                                    FFERROR_NOT_READY, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
