/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vsr_window_input(uint64_t raw, uint64_t shell, uint64_t ch)
{
    AVFrame *in = vsr_frame(shell);
    AudioSurroundContext *s = vsr_ctx(raw)->priv;
    size_t window = (size_t)s->win_size * sizeof(float);
    return vive_surround_analysis_window(in->extended_data[ch], (size_t)in->nb_samples * sizeof(float),
                                         (uint8_t *)s->window_func_lut, window,
                                         s->input_in->extended_data[ch], window, s->window->extended_data[ch], window,
                                         s->hop_size, av_float2int(s->input_levels[ch]), HAVE_BIGENDIAN);
}

bool vsr_fft(uint64_t raw, uint64_t ch)
{
    AudioSurroundContext *s = vsr_ctx(raw)->priv;
    s->tx_fn(s->rdft[ch], s->input->extended_data[ch], s->window->extended_data[ch], sizeof(float));
    return true;
}

bool vsr_lfe_options(uint64_t raw, uint64_t *requested, uint64_t *present)
{
    AudioSurroundContext *s = vsr_ctx(raw)->priv;
    *requested = s->output_lfe;
    *present = s->create_lfe;
    return true;
}

bool vsr_analyze(uint64_t raw, uint64_t emit_lfe)
{
    AudioSurroundContext *s = vsr_ctx(raw)->priv;
    const uint8_t *planes[6] = { 0 };
    size_t lengths[6] = { 0 };
    for (int ch = 0; ch < s->nb_in_channels; ch++) {
        planes[ch] = s->input->extended_data[ch];
        lengths[ch] = (size_t)s->rdft_size * sizeof(AVComplexFloat);
    }
    return vive_surround_analyze(planes[0], lengths[0], planes[1], lengths[1], planes[2], lengths[2],
                                 planes[3], lengths[3], planes[4], lengths[4], planes[5], lengths[5],
                                 s->scene, (size_t)s->rdft_size * 64, s->mode, emit_lfe,
                                 s->lfe_mode, av_float2int(s->lowcut), av_float2int(s->highcut),
                                 av_float2int(s->angle), av_float2int(s->focus), HAVE_BIGENDIAN);
}

bool vsr_spectrum_output(uint64_t raw, uint64_t ch)
{
    AudioSurroundContext *s = vsr_ctx(raw)->priv;
    int role = sc_map[av_channel_layout_channel_from_index(&s->out_ch_layout, ch)];
    size_t bins = s->rdft_size;
    return vive_surround_synthesize(s->scene, bins * 64, s->output->extended_data[ch],
                                    bins * sizeof(AVComplexFloat), s->sfactors->extended_data[ch],
                                    bins * sizeof(float), s->mode, role, av_float2int(s->f_x[role]),
                                    av_float2int(s->f_y[role]), av_float2int(s->smooth), HAVE_BIGENDIAN);
}

bool vsr_ifft(uint64_t raw, uint64_t ch)
{
    AudioSurroundContext *s = vsr_ctx(raw)->priv;
    s->itx_fn(s->irdft[ch], s->output_out->extended_data[ch], s->output->extended_data[ch],
              sizeof(AVComplexFloat));
    return true;
}

bool vsr_overlap_add(uint64_t raw, uint64_t shell, uint64_t ch)
{
    AudioSurroundContext *s = vsr_ctx(raw)->priv;
    AVFrame *out = vsr_frame(shell);
    size_t window = (size_t)s->win_size * sizeof(float);
    return vive_surround_synthesis_window(s->output_out->extended_data[ch], window,
                                          (uint8_t *)s->window_func_lut, window,
                                          s->overlap_buffer->extended_data[ch], 2 * window,
                                          out->extended_data[ch], (size_t)s->hop_size * sizeof(float),
                                          av_float2int(s->output_levels[ch]), av_float2int(s->win_gain),
                                          HAVE_BIGENDIAN);
}

typedef struct SurroundSlice {
    AVFrame *frame;
    int inverse;
} SurroundSlice;

static int vsr_slice(AVFilterContext *ctx, void *arg, int job, int jobs)
{
    SurroundSlice *slice = arg;
    return vive_surround_slice((uintptr_t)ctx, (uintptr_t)slice->frame,
                               slice->frame->ch_layout.nb_channels, job, jobs, slice->inverse)
           ? 0 : AVERROR_BUG;
}

static bool vsr_execute(uint64_t raw, uint64_t frame, int inverse)
{
    AVFilterContext *ctx = vsr_ctx(raw);
    AVFrame *f = vsr_frame(frame);
    SurroundSlice slice = { f, inverse };
    int results[SC_NB];
    int jobs = FFMIN(f->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx));
    if (ff_filter_execute(ctx, vsr_slice, &slice, results, jobs) < 0)
        return false;
    for (int i = 0; i < jobs; i++)
        if (results[i] < 0)
            return false;
    return true;
}

bool vsr_forward_rows(uint64_t raw, uint64_t input)
{
    return vsr_execute(raw, input, 0);
}

bool vsr_inverse_rows(uint64_t raw, uint64_t output)
{
    return vsr_execute(raw, output, 1);
}

bool vsr_downstream(uint64_t raw, uint64_t *code)
{
    *code = ff_outlink_get_status(vsr_ctx(raw)->outputs[0]);
    return true;
}

bool vsr_stop(uint64_t raw, uint64_t code)
{
    ff_inlink_set_status(vsr_ctx(raw)->inputs[0], (int)(int64_t)code);
    return true;
}

bool vsr_hop_size(uint64_t raw, uint64_t *hop)
{
    AudioSurroundContext *s = vsr_ctx(raw)->priv;
    *hop = s->hop_size;
    return true;
}

bool vsr_take(uint64_t raw, uint64_t hop, uint64_t *frame, uint64_t *code)
{
    AVFrame *in = NULL;
    *code = ff_inlink_consume_samples(vsr_ctx(raw)->inputs[0], hop, hop, &in);
    *frame = (uintptr_t)in;
    return true;
}

bool vsr_allocate(uint64_t raw, uint64_t *frame)
{
    AVFilterContext *ctx = vsr_ctx(raw);
    AudioSurroundContext *s = ctx->priv;
    AVFrame *out = ff_get_audio_buffer(ctx->outputs[0], s->hop_size);
    if (!out)
        return false;
    *frame = (uintptr_t)out;
    return true;
}

bool vsr_properties(uint64_t input, uint64_t output)
{
    AVFrame *in = vsr_frame(input), *out = vsr_frame(output);
    av_frame_copy_props(out, in);
    out->nb_samples = in->nb_samples;
    return true;
}

bool vsr_free(uint64_t frame)
{
    AVFrame *f = vsr_frame(frame);
    av_frame_free(&f);
    return true;
}

bool vsr_send(uint64_t raw, uint64_t frame, uint64_t *code)
{
    *code = ff_filter_frame(vsr_ctx(raw)->outputs[0], vsr_frame(frame));
    return true;
}

bool vsr_queued(uint64_t raw, uint64_t *count)
{
    *count = ff_inlink_queued_samples(vsr_ctx(raw)->inputs[0]);
    return true;
}

bool vsr_ready(uint64_t raw)
{
    ff_filter_set_ready(vsr_ctx(raw), 10);
    return true;
}

bool vsr_ack(uint64_t raw, uint64_t *changed, uint64_t *code, uint64_t *pts)
{
    int status = 0;
    int64_t timestamp = 0;
    *changed = ff_inlink_acknowledge_status(vsr_ctx(raw)->inputs[0], &status, &timestamp);
    *code = status;
    *pts = timestamp;
    return true;
}

bool vsr_publish(uint64_t raw, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vsr_ctx(raw)->outputs[0], (int)(int64_t)code, (int64_t)pts);
    return true;
}

bool vsr_wanted(uint64_t raw, uint64_t *wanted)
{
    *wanted = ff_outlink_frame_wanted(vsr_ctx(raw)->outputs[0]);
    return true;
}

bool vsr_request(uint64_t raw)
{
    ff_inlink_request_frame(vsr_ctx(raw)->inputs[0]);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    uint64_t status;
    if (!vive_surround_activate((uintptr_t)ctx, FFERROR_NOT_READY, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
