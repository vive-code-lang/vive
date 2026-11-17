/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct AfirFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **inputs, **outputs;
    AVFilterChannelLayouts *main, *mono;
} AfirFormats;
typedef struct AfirCommand {
    AVFilterContext *ctx;
    const char *name, *argument;
    char *response;
    int size, flags;
} AfirCommand;

bool vafir_current(uint64_t h, uint64_t ir) { af_state(h)->selir = ir; return true; }
bool vafir_previous(uint64_t h, uint64_t ir) { af_state(h)->prev_selir = ir; return true; }
bool vafir_main_pad(uint64_t h, uint64_t *rc)
{
    AVFilterPad pad = {.name = "main", .type = AVMEDIA_TYPE_AUDIO};
    *rc = ff_append_inpad(af_ctx(h), &pad);
    return true;
}
bool vafir_impulse_pad(uint64_t h, uint64_t i, uint64_t *rc)
{
    AVFilterPad pad = {.name = av_asprintf("ir%d", (int)i), .type = AVMEDIA_TYPE_AUDIO};
    *rc = pad.name ? ff_append_inpad_free_name(af_ctx(h), &pad) : AVERROR(ENOMEM);
    return true;
}
bool vafir_block_sizes(uint64_t h, uint64_t first, uint64_t last)
{
    af_state(h)->min_part_size = first;
    af_state(h)->max_part_size = last;
    return true;
}
bool vafir_primary_layout(uint64_t h)
{
    AfirFormats *q = (AfirFormats *)(uintptr_t)h;
    q->main = ff_all_channel_counts();
    return true;
}
bool vafir_attach_primary(uint64_t h, uint64_t out, uint64_t *rc)
{
    AfirFormats *q = (AfirFormats *)(uintptr_t)h;
    *rc = ff_channel_layouts_ref(q->main, &(out ? q->outputs : q->inputs)[0]->channel_layouts);
    return true;
}
bool vafir_mono_layout(uint64_t h, uint64_t *rc)
{
    AfirFormats *q = (AfirFormats *)(uintptr_t)h;
    *rc = ff_add_channel_layout(&q->mono, &(AVChannelLayout)AV_CHANNEL_LAYOUT_MONO);
    return true;
}
bool vafir_attach_impulse(uint64_t h, uint64_t i, uint64_t *rc)
{
    AfirFormats *q = (AfirFormats *)(uintptr_t)h;
    *rc = ff_channel_layouts_ref(q->mono, &q->inputs[i]->channel_layouts);
    return true;
}
bool vafir_sample_formats(uint64_t h, uint64_t single, uint64_t wide, uint64_t *rc)
{
    AfirFormats *q = (AfirFormats *)(uintptr_t)h;
    enum AVSampleFormat formats[3];
    int n = 0;
    if (single) formats[n++] = AV_SAMPLE_FMT_FLTP;
    if (wide) formats[n++] = AV_SAMPLE_FMT_DBLP;
    formats[n] = AV_SAMPLE_FMT_NONE;
    *rc = ff_set_sample_formats_from_list2(q->ctx, q->inputs, q->outputs, formats);
    return true;
}
bool vafir_output_clock(uint64_t h, uint64_t mono, uint64_t *rc)
{
    AVFilterContext *ctx = af_ctx(h);
    AudioFIRContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0], *out = ctx->outputs[0];
    s->one2many = mono;
    out->sample_rate = in->sample_rate;
    out->time_base = in->time_base;
    *rc = av_channel_layout_copy(&out->ch_layout, &in->ch_layout);
    if ((int64_t)*rc >= 0) {
        s->format = out->format;
        s->nb_channels = out->ch_layout.nb_channels;
    }
    return true;
}
bool vafir_channel_arrays(uint64_t h, uint64_t count)
{
    AudioFIRContext *s = af_state(h);
    av_freep(&s->ch_gain); av_freep(&s->loading);
    s->ch_gain = av_calloc(count, sizeof(*s->ch_gain));
    s->loading = av_calloc(count, sizeof(*s->loading));
    return s->ch_gain && s->loading;
}
bool vafir_fade_buffer(uint64_t h, uint64_t group, uint64_t side, uint64_t count)
{
    AudioFIRContext *s = af_state(h);
    AVFrame **buffer = &(group ? s->xfade : s->fadein)[side];
    av_frame_free(buffer);
    *buffer = ff_get_audio_buffer(af_ctx(h)->outputs[0], count);
    return *buffer != NULL;
}
bool vafir_fill_ramp(uint64_t h, uint64_t ch, uint64_t size)
{
    AudioFIRContext *s = af_state(h);
    uint8_t *up = s->xfade[0]->extended_data[ch], *down = s->xfade[1]->extended_data[ch];
    if (s->format == AV_SAMPLE_FMT_FLTP)
        return vive_afir_ramp_f32(up, size * sizeof(float), down, size * sizeof(float), size, HAVE_BIGENDIAN);
    return vive_afir_ramp_f64(up, size * sizeof(double), down, size * sizeof(double), size, HAVE_BIGENDIAN);
}
bool vafir_segments(uint64_t h, uint64_t ir, uint64_t *count) { *count = af_state(h)->nb_segments[ir]; return true; }
bool vafir_release_segment(uint64_t h, uint64_t ir, uint64_t segment)
{
    uninit_segment(af_ctx(h), &af_state(h)->seg[ir][segment]);
    return true;
}
bool vafir_release_impulse(uint64_t h, uint64_t ir)
{
    AudioFIRContext *s = af_state(h);
    av_frame_free(&s->ir[ir]); av_frame_free(&s->norm_ir[ir]);
    return true;
}
bool vafir_release_channels(uint64_t h)
{
    AudioFIRContext *s = af_state(h);
    av_freep(&s->ch_gain); av_freep(&s->loading);
    return true;
}
bool vafir_release_fade(uint64_t h, uint64_t group, uint64_t side)
{
    AudioFIRContext *s = af_state(h);
    av_frame_free(&(group ? s->xfade : s->fadein)[side]);
    return true;
}
bool vafir_option(uint64_t raw, uint64_t *rc, uint64_t *selected)
{
    AfirCommand *cmd = (AfirCommand *)(uintptr_t)raw;
    *rc = ff_filter_process_command(cmd->ctx, cmd->name, cmd->argument, cmd->response, cmd->size, cmd->flags);
    *selected = ((AudioFIRContext *)cmd->ctx->priv)->selir;
    return true;
}
bool vafir_set_loading(uint64_t h, uint64_t ch, uint64_t value) { af_state(h)->loading[ch] = value; return true; }

static av_cold int init(AVFilterContext *ctx)
{
    const AudioFIRContext *s = ctx->priv;
    uint64_t rc;
    return vive_afir_init((uintptr_t)ctx, s->nb_irs, s->selir, s->minp, s->maxp, &rc)
           ? (int)(int64_t)rc : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    vive_afir_close((uintptr_t)ctx, ((AudioFIRContext *)ctx->priv)->nb_irs);
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    const AudioFIRContext *s = ctx->priv;
    AfirFormats q = {.ctx = ctx, .inputs = in, .outputs = out};
    uint64_t rc;
    return vive_afir_formats((uintptr_t)&q, s->ir_format, ctx->nb_inputs, s->precision, &rc)
           ? (int)(int64_t)rc : AVERROR_BUG;
}
static int config_output(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    const AudioFIRContext *s = ctx->priv;
    uint64_t rc;
    return vive_afir_config((uintptr_t)ctx, ctx->inputs[0]->ch_layout.nb_channels,
                            ctx->inputs[1 + s->selir]->ch_layout.nb_channels, s->min_part_size,
                            AVERROR(ENOMEM), &rc) ? (int)(int64_t)rc : AVERROR_BUG;
}
static int process_command(AVFilterContext *ctx, const char *name, const char *arg,
                           char *response, int size, int flags)
{
    const AudioFIRContext *s = ctx->priv;
    AfirCommand cmd = {ctx, name, arg, response, size, flags};
    uint64_t rc;
    return vive_afir_command((uintptr_t)ctx, (uintptr_t)&cmd, s->nb_irs, s->selir, s->nb_channels, &rc)
           ? (int)(int64_t)rc : AVERROR_BUG;
}
