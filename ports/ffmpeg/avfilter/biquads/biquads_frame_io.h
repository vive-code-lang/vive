/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVFilterLink *vbi_link(uint64_t link)
{
    return (AVFilterLink *)(uintptr_t)link;
}
static AVFrame *vbi_frame(uint64_t frame)
{
    return (AVFrame *)(uintptr_t)frame;
}

bool vbi_bypass(uint64_t link, uint64_t *flag)
{
    BiquadsContext *s = vbi_link(link)->dst->priv;
    *flag = s->bypass;
    return true;
}

bool vbi_layout(uint64_t link, uint64_t *why)
{
    AVFilterLink *in = vbi_link(link);
    BiquadsContext *s = in->dst->priv;
    int ret = av_channel_layout_copy(&s->ch_layout, &in->ch_layout);
    if (ret < 0) {
        *why = -(int64_t)ret;
        return false;
    }
    if (strcmp(s->ch_layout_str, "all"))
        av_channel_layout_from_string(&s->ch_layout, s->ch_layout_str);
    return true;
}

bool vbi_geometry(uint64_t link, uint64_t input, uint64_t *writable, uint64_t *block)
{
    BiquadsContext *s = vbi_link(link)->dst->priv;
    *writable = av_frame_is_writable(vbi_frame(input));
    *block = s->block_samples;
    return true;
}

bool vbi_output_new(uint64_t link, uint64_t input, uint64_t block, uint64_t *output, uint64_t *why)
{
    AVFrame *in = vbi_frame(input);
    AVFrame *out = ff_get_audio_buffer(vbi_link(link)->dst->outputs[0], block ? (int)block : in->nb_samples);
    if (!out) {
        *why = -(int64_t)AVERROR(ENOMEM);
        return false;
    }
    av_frame_copy_props(out, in);
    *output = (uintptr_t)out;
    return true;
}

bool vbi_release(uint64_t raw)
{
    AVFrame *frame = vbi_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vbi_forward(uint64_t link, uint64_t raw, uint64_t *why)
{
    *why = -(int64_t)ff_filter_frame(vbi_link(link)->dst->outputs[0], vbi_frame(raw));
    return true;
}

bool vbi_channels(uint64_t link, uint64_t input, uint64_t output, uint64_t eof, uint64_t *empty)
{
    AVFilterContext *ctx = vbi_link(link)->dst;
    AVFilterLink *out = ctx->outputs[0];
    BiquadsContext *s = ctx->priv;
    ThreadData td = { vbi_frame(input), vbi_frame(output), (int)eof };
    *empty = s->pts == AV_NOPTS_VALUE;
    ff_filter_execute(ctx, filter_channel, &td, NULL,
                      FFMIN(out->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx)));
    for (int ch = 0; ch < out->ch_layout.nb_channels; ch++) {
        if (s->clip[ch] > 0)
            av_log(ctx, AV_LOG_WARNING, "Channel %d clipping %d times. Please reduce gain.\n", ch, s->clip[ch]);
        s->clip[ch] = 0;
    }
    return true;
}

bool vbi_timestamp(uint64_t link, uint64_t input, uint64_t output)
{
    BiquadsContext *s = vbi_link(link)->dst->priv;
    AVFrame *in = vbi_frame(input), *out = vbi_frame(output);
    int length = in->nb_samples;
    int64_t pts = in->pts;
    out->pts = s->pts;
    out->nb_samples = s->nb_samples;
    s->pts = pts;
    s->nb_samples = length;
    return true;
}

bool vbi_ready(uint64_t link)
{
    ff_filter_set_ready(vbi_link(link)->dst, 10);
    return true;
}

/* Preserve the three original libm evaluations. */
bool vbi_sine(uint64_t x, uint64_t *bits)
{
    *bits = av_double2int(sin(av_int2double(x)));
    return true;
}
bool vbi_square_root(uint64_t x, uint64_t *bits)
{
    *bits = av_double2int(sqrt(av_int2double(x)));
    return true;
}
bool vbi_sinh(uint64_t x, uint64_t *bits)
{
    *bits = av_double2int(sinh(av_int2double(x)));
    return true;
}

bool vbi_output_status(uint64_t link, uint64_t *code)
{
    *code = (int64_t)ff_outlink_get_status(vbi_link(link)->dst->outputs[0]);
    return true;
}

bool vbi_stop_input(uint64_t link, uint64_t code)
{
    ff_inlink_set_status(vbi_link(link), (int64_t)code);
    return true;
}

bool vbi_take_input(uint64_t link, uint64_t block, uint64_t *raw, uint64_t *why)
{
    AVFrame *frame = NULL;
    int ret = block ? ff_inlink_consume_samples(vbi_link(link), block, block, &frame)
                    : ff_inlink_consume_frame(vbi_link(link), &frame);
    if (ret < 0) {
        *why = -(int64_t)ret;
        return false;
    }
    *raw = (uintptr_t)frame;
    return true;
}

bool vbi_queued(uint64_t link, uint64_t *samples)
{
    *samples = ff_inlink_queued_samples(vbi_link(link));
    return true;
}

bool vbi_input_status(uint64_t link, uint64_t *code, uint64_t *pts)
{
    int raw_status;
    int64_t raw_pts;
    if (!ff_inlink_acknowledge_status(vbi_link(link), &raw_status, &raw_pts))
        return false;
    *code = (int64_t)raw_status;
    *pts = raw_pts;
    return true;
}

bool vbi_drain_input(uint64_t link, uint64_t block, uint64_t *raw, uint64_t *why)
{
    AVFrame *frame = ff_get_audio_buffer(vbi_link(link)->dst->outputs[0], block);
    if (!frame) {
        *why = -(int64_t)AVERROR(ENOMEM);
        return false;
    }
    *raw = (uintptr_t)frame;
    return true;
}

bool vbi_publish_status(uint64_t link, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vbi_link(link)->dst->outputs[0], (int64_t)code, (int64_t)pts);
    return true;
}

bool vbi_output_wanted(uint64_t link)
{
    return ff_outlink_frame_wanted(vbi_link(link)->dst->outputs[0]);
}

bool vbi_request_input(uint64_t link)
{
    ff_inlink_request_frame(vbi_link(link));
    return true;
}

static AVFrame **vbi_slot(BiquadsContext *s, uint64_t slot)
{
    return slot < 2 ? &s->cache[slot] : &s->block[slot - 2];
}

bool vbi_ensure_frame(uint64_t link, uint64_t slot, uint64_t samples)
{
    AVFilterLink *out = vbi_link(link);
    BiquadsContext *s = out->src->priv;
    AVFrame **frame = vbi_slot(s, slot);
    if (!*frame)
        *frame = ff_get_audio_buffer(out, samples);
    return *frame != NULL;
}

bool vbi_ensure_clips(uint64_t link)
{
    AVFilterLink *out = vbi_link(link);
    BiquadsContext *s = out->src->priv;
    if (!s->clip)
        s->clip = av_calloc(out->ch_layout.nb_channels, sizeof(*s->clip));
    return s->clip != NULL;
}

bool vbi_silence(uint64_t link, uint64_t slot)
{
    BiquadsContext *s = vbi_link(link)->src->priv;
    AVFrame *frame = *vbi_slot(s, slot);
    av_samples_set_silence(frame->extended_data, 0, frame->nb_samples, frame->ch_layout.nb_channels, frame->format);
    return true;
}

bool vbi_drop_slot(uint64_t ctx, uint64_t slot)
{
    BiquadsContext *s = ((AVFilterContext *)(uintptr_t)ctx)->priv;
    av_frame_free(vbi_slot(s, slot));
    return true;
}

bool vbi_drop_clips(uint64_t ctx)
{
    BiquadsContext *s = ((AVFilterContext *)(uintptr_t)ctx)->priv;
    av_freep(&s->clip);
    return true;
}

bool vbi_drop_layout(uint64_t ctx)
{
    BiquadsContext *s = ((AVFilterContext *)(uintptr_t)ctx)->priv;
    av_channel_layout_uninit(&s->ch_layout);
    return true;
}
/* FFmpeg's original ordered comparisons can raise FE_INVALID on a quiet
 * NaN frequency. Inlining into the caller-local export let Clang fold the
 * comparisons into a quiet test. Keep the native operation at its own boundary. */
av_noinline bool vbi_invalid_frequency(uint64_t angle, uint64_t *invalid)
{
    double w0 = av_int2double(angle);
    *invalid = w0 > M_PI || w0 <= 0.;
    return true;
}

bool vbi_formats(uint64_t ctx, uint64_t input, uint64_t output, uint64_t mask, uint64_t *why)
{
    static const enum AVSampleFormat choices[] = {
        AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32P, AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBLP
    };
    enum AVSampleFormat formats[5];
    unsigned size = 0;
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(choices); i++)
        if (mask & (1U << i))
            formats[size++] = choices[i];
    formats[size] = AV_SAMPLE_FMT_NONE;
    *why = -(int64_t)ff_set_sample_formats_from_list2((const AVFilterContext *)(uintptr_t)ctx,
                    (AVFilterFormatsConfig **)(uintptr_t)input, (AVFilterFormatsConfig **)(uintptr_t)output, formats);
    return true;
}

bool vbi_apply_command(uint64_t ctx, uint64_t cmd, uint64_t args, uint64_t out,
                       uint64_t len, uint64_t flags, uint64_t *why)
{
    *why = -(int64_t)ff_filter_process_command((AVFilterContext *)(uintptr_t)ctx,
                    (const char *)(uintptr_t)cmd, (const char *)(uintptr_t)args,
                    (char *)(uintptr_t)out, len, flags);
    return true;
}

bool vbi_configure(uint64_t ctx, uint64_t *why)
{
    *why = -(int64_t)config_filter(((AVFilterContext *)(uintptr_t)ctx)->outputs[0], 0);
    return true;
}
static AVFrame *vbi_plane(BiquadChannelJob *job, uint64_t index)
{
    BiquadsContext *s = job->ctx->priv;
    if (index == 0) return job->td->in;
    if (index == 1) return job->td->out;
    return s->block[index - 2];
}

bool vbi_copy_plane(uint64_t raw, uint64_t src, uint64_t dst, uint64_t from, uint64_t to, uint64_t count)
{
    BiquadChannelJob *job = (BiquadChannelJob *)(uintptr_t)raw;
    BiquadsContext *s = job->ctx->priv;
    AVFrame *in = vbi_plane(job, src), *out = vbi_plane(job, dst);
    size_t width = s->block_align;
    return vive_biquad_plane_copy(in->extended_data[job->ch], (size_t)in->nb_samples * width,
                                  out->extended_data[job->ch], (size_t)out->nb_samples * width,
                                  from * width, to * width, count * width);
}

bool vbi_pad_plane(uint64_t raw, uint64_t from, uint64_t count)
{
    BiquadChannelJob *job = (BiquadChannelJob *)(uintptr_t)raw;
    BiquadsContext *s = job->ctx->priv;
    AVFrame *plane = s->block[0];
    size_t width = s->block_align;
    return vive_biquad_plane_zero(plane->extended_data[job->ch], (size_t)plane->nb_samples * width,
                                 from * width, count * width);
}

bool vbi_slide_plane(uint64_t raw, uint64_t block)
{
    BiquadChannelJob *job = (BiquadChannelJob *)(uintptr_t)raw;
    BiquadsContext *s = job->ctx->priv;
    AVFrame *plane = s->block[0];
    size_t width = s->block_align;
    return vive_biquad_plane_slide(plane->extended_data[job->ch], (size_t)plane->nb_samples * width,
                                  block * width, block * width);
}

bool vbi_copy_cache(uint64_t raw)
{
    BiquadChannelJob *job = (BiquadChannelJob *)(uintptr_t)raw;
    BiquadsContext *s = job->ctx->priv;
    AVFrame *in = s->cache[0], *out = s->cache[1];
    av_samples_copy(out->extended_data, in->extended_data, 0, 0, in->nb_samples, in->ch_layout.nb_channels, in->format);
    return true;
}

bool vbi_clear_cache(uint64_t raw)
{
    BiquadChannelJob *job = (BiquadChannelJob *)(uintptr_t)raw;
    BiquadsContext *s = job->ctx->priv;
    AVFrame *plane = s->cache[1];
    av_samples_set_silence(plane->extended_data, 0, plane->nb_samples, plane->ch_layout.nb_channels, plane->format);
    return true;
}

bool vbi_reverse_plane(uint64_t raw, uint64_t from, uint64_t to, uint64_t count)
{
    BiquadChannelJob *job = (BiquadChannelJob *)(uintptr_t)raw;
    BiquadsContext *s = job->ctx->priv;
    AVFrame *in = vbi_plane(job, from), *out = vbi_plane(job, to);
    size_t width = s->block_align;
    return vive_biquad_reverse(in->extended_data[job->ch], (size_t)in->nb_samples * width,
                               out->extended_data[job->ch], (size_t)out->nb_samples * width, width, 0, 0, count);
}

bool vbi_filter_row(uint64_t raw, uint64_t from, uint64_t to, uint64_t offset, uint64_t count, uint64_t cache)
{
    BiquadChannelJob *job = (BiquadChannelJob *)(uintptr_t)raw;
    BiquadsContext *s = job->ctx->priv;
    AVFrame *in = vbi_plane(job, from), *out = vbi_plane(job, to);
    if (offset > in->nb_samples || count > in->nb_samples - offset ||
        offset > out->nb_samples || count > out->nb_samples - offset)
        return false;
    size_t at = offset * s->block_align;
    s->filter(s, in->extended_data[job->ch] + at, out->extended_data[job->ch] + at, count,
              s->cache[cache]->extended_data[job->ch], s->clip + job->ch, job->ctx->is_disabled);
    return true;
}
