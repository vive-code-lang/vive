/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEADPHONE_SETUP_H
#define VIVE_FFMPEG_HEADPHONE_SETUP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vhp_resolve(const uint8_t *, size_t, uint64_t *);
bool vhp_map_warning(uint64_t, const uint8_t *, size_t, uint64_t);
bool vhp_map_channel(uint64_t, uint64_t, uint64_t);
bool vhp_read_map(uint64_t, uint64_t *, uint64_t *);
bool vhp_set_map(uint64_t, uint64_t, uint64_t, uint64_t);
bool vhp_add_pad(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vhp_choose_reduction(uint64_t);
bool vhp_report(uint64_t, uint64_t, uint64_t);
bool vhp_sample_format(uint64_t, uint64_t *);
bool vhp_signal_layout(uint64_t, uint64_t *);
bool vhp_stereo_layout(uint64_t, uint64_t *);
bool vhp_impulse_layout(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vhp_find_lfe(uint64_t);
bool vhp_set_lfe_gain(uint64_t, uint64_t);
bool vhp_release_tx(uint64_t, uint64_t, uint64_t);
bool vhp_release_array(uint64_t, uint64_t, uint64_t);
bool vive_headphone_map(uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_headphone_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_headphone_formats(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_headphone_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_headphone_uninit(uint64_t);
#endif

#ifdef VIVE_HEADPHONE_IMPLEMENTATION
static AVFilterContext *vhp_setup_context(uint64_t raw)
{
    return (AVFilterContext *)(uintptr_t)raw;
}

static bool vhp_gain(float gain, int channels, float lfe, float *value)
{
    uint64_t exponent;
    if (!vive_headphone_gain_exponent(av_float2int(gain), channels, av_float2int(lfe), &exponent))
        return false;
    *value = expf(av_int2float((uint32_t)exponent));
    return true;
}

bool vhp_resolve(const uint8_t *token, size_t size, uint64_t *channel)
{
    *channel = av_channel_from_string((const char *)token);
    return true;
}

bool vhp_map_warning(uint64_t raw, const uint8_t *token, size_t size, uint64_t duplicate)
{
    av_log(vhp_setup_context(raw), AV_LOG_WARNING, duplicate ? "Ignoring duplicate channel '%s'.\n" :
           "Failed to parse '%s' as channel name.\n", (const char *)token);
    return true;
}

bool vhp_map_channel(uint64_t raw, uint64_t index, uint64_t channel)
{
    HeadphoneContext *s = vhp_setup_context(raw)->priv;
    s->mapping[index] = channel;
    return true;
}

bool vhp_read_map(uint64_t raw, uint64_t *count, uint64_t *mask)
{
    HeadphoneContext *s = vhp_setup_context(raw)->priv;
    return vive_headphone_map((uint8_t *)s->map, strlen(s->map) + 1, raw, count, mask);
}

bool vhp_set_map(uint64_t raw, uint64_t count, uint64_t mask, uint64_t inputs)
{
    HeadphoneContext *s = vhp_setup_context(raw)->priv;
    s->nb_irs = count;
    s->nb_hrir_inputs = inputs;
    av_channel_layout_from_mask(&s->map_channel_layout, mask);
    return true;
}

static int config_input(AVFilterLink *inlink);
static int config_ir(AVFilterLink *inlink);

bool vhp_add_pad(uint64_t raw, uint64_t index, uint64_t main, uint64_t *status)
{
    AVFilterContext *ctx = vhp_setup_context(raw);
    AVFilterPad pad = { .name = "in0", .type = AVMEDIA_TYPE_AUDIO, .config_props = config_input };
    if (main) {
        *status = ff_append_inpad(ctx, &pad);
    } else {
        pad.config_props = config_ir;
        pad.name = av_asprintf("hrir%d", (int)index);
        *status = pad.name ? ff_append_inpad_free_name(ctx, &pad) : AVERROR(ENOMEM);
    }
    return true;
}

bool vhp_choose_reduction(uint64_t raw)
{
    HeadphoneContext *s = vhp_setup_context(raw)->priv;
    s->time_mode = vhp_time_mode();
    return true;
}

bool vhp_report(uint64_t raw, uint64_t kind, uint64_t count)
{
    AVFilterContext *ctx = vhp_setup_context(raw);
    if (!kind)
        av_log(ctx, AV_LOG_ERROR, "Valid mapping must be set.\n");
    else if (kind == 1)
        av_log(ctx, AV_LOG_ERROR, "Number of HRIRs must be >= %d.\n", (int)count);
    else if (kind == 2)
        av_log(ctx, AV_LOG_ERROR, "Number of channels in HRIR stream must be >= %d.\n", (int)count);
    else
        av_log(ctx, AV_LOG_ERROR, "Stereo HRIR input has only %d channel.\n", (int)count);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    HeadphoneContext *s = ctx->priv;
    uint64_t status;
    if (!vive_headphone_init((uintptr_t)ctx, s->map != NULL, s->hrir_fmt == HRIR_MULTI,
                             s->type == TIME_DOMAIN, AVERROR(EINVAL), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

typedef struct VHPFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **inputs, **outputs;
    AVFilterChannelLayouts *stereo;
} VHPFormats;

bool vhp_sample_format(uint64_t raw, uint64_t *status)
{
    VHPFormats *q = (VHPFormats *)(uintptr_t)raw;
    static const enum AVSampleFormat formats[] = { AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_NONE };
    *status = ff_set_sample_formats_from_list2(q->ctx, q->inputs, q->outputs, formats);
    return true;
}

bool vhp_signal_layout(uint64_t raw, uint64_t *status)
{
    VHPFormats *q = (VHPFormats *)(uintptr_t)raw;
    AVFilterChannelLayouts *layouts = ff_all_channel_layouts();
    *status = layouts ? ff_channel_layouts_ref(layouts, &q->inputs[0]->channel_layouts) : AVERROR(ENOMEM);
    return true;
}

bool vhp_stereo_layout(uint64_t raw, uint64_t *status)
{
    VHPFormats *q = (VHPFormats *)(uintptr_t)raw;
    int ret = ff_add_channel_layout(&q->stereo, &(AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO);
    *status = ret < 0 ? ret : ff_channel_layouts_ref(q->stereo, &q->outputs[0]->channel_layouts);
    return true;
}

bool vhp_impulse_layout(uint64_t raw, uint64_t pad, uint64_t multi, uint64_t *status)
{
    VHPFormats *q = (VHPFormats *)(uintptr_t)raw;
    AVFilterChannelLayouts *layouts = multi ? ff_all_channel_counts() : q->stereo;
    *status = layouts ? ff_channel_layouts_ref(layouts, &q->inputs[pad]->channel_layouts) : AVERROR(ENOMEM);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **cfg_in,
                         AVFilterFormatsConfig **cfg_out)
{
    const HeadphoneContext *s = ctx->priv;
    VHPFormats q = { ctx, cfg_in, cfg_out, NULL };
    uint64_t status;
    if (!vive_headphone_formats((uintptr_t)&q, s->nb_hrir_inputs, s->hrir_fmt == HRIR_MULTI, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

bool vhp_find_lfe(uint64_t raw)
{
    AVFilterContext *ctx = vhp_setup_context(raw);
    HeadphoneContext *s = ctx->priv;
    s->lfe_channel = av_channel_layout_index_from_channel(&ctx->inputs[0]->ch_layout, AV_CHAN_LOW_FREQUENCY);
    return true;
}

bool vhp_set_lfe_gain(uint64_t raw, uint64_t channels)
{
    HeadphoneContext *s = vhp_setup_context(raw)->priv;
    return vhp_gain(s->gain, channels, s->lfe_gain, &s->gain_lfe);
}

static int vhp_layout(AVFilterContext *ctx, bool output)
{
    HeadphoneContext *s = ctx->priv;
    bool multi = s->hrir_fmt == HRIR_MULTI;
    int ir_channels = output && multi ? ctx->inputs[1]->ch_layout.nb_channels : 0;
    uint64_t status;
    if (!vive_headphone_layout((uintptr_t)ctx, output, multi, s->nb_irs, ctx->inputs[0]->ch_layout.nb_channels,
                               ir_channels, AVERROR(EINVAL), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static int config_input(AVFilterLink *inlink)
{
    return vhp_layout(inlink->dst, false);
}

static int config_ir(AVFilterLink *inlink)
{
    AVFilterContext *ctx = inlink->dst;
    HeadphoneContext *s = ctx->priv;
    uint64_t status;
    if (!vive_headphone_layout((uintptr_t)ctx, 2, s->hrir_fmt == HRIR_MULTI, s->nb_irs, 0,
                               inlink->ch_layout.nb_channels, AVERROR_INVALIDDATA, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static int config_output(AVFilterLink *outlink)
{
    return vhp_layout(outlink->src, true);
}

bool vhp_release_tx(uint64_t raw, uint64_t bank, uint64_t ear)
{
    HeadphoneContext *s = vhp_setup_context(raw)->priv;
    av_tx_uninit(bank ? &s->fft[ear] : &s->ifft[ear]);
    return true;
}

bool vhp_release_array(uint64_t raw, uint64_t bank, uint64_t ear)
{
    HeadphoneContext *s = vhp_setup_context(raw)->priv;
    void *slot[] = { &s->data_ir[ear], &s->ringbuffer[ear], &s->temp_src[ear], &s->out_fft[ear],
                     &s->in_fft[ear], &s->temp_afft[ear], &s->data_hrtf[ear] };
    av_freep(slot[bank]);
    return true;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    vive_headphone_uninit((uintptr_t)ctx);
}
#endif
