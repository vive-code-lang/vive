/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vafir_output_status(uint64_t h, uint64_t *rc) { *rc = ff_outlink_get_status(af_ctx(h)->outputs[0]); return true; }
bool vafir_stop_input(uint64_t h, uint64_t i, uint64_t rc) { ff_inlink_set_status(af_ctx(h)->inputs[i], (int)rc); return true; }
bool vafir_ir_state(uint64_t h, uint64_t ir, uint64_t *ended, uint64_t *loaded)
{
    const AudioFIRContext *s = af_state(h);
    *ended = s->eof_coeffs[ir]; *loaded = s->have_coeffs[ir];
    return true;
}
bool vafir_queued(uint64_t h, uint64_t i, uint64_t *count) { *count = ff_inlink_queued_samples(af_ctx(h)->inputs[i]); return true; }
bool vafir_available(uint64_t h, uint64_t i, uint64_t n, uint64_t *ready)
{
    *ready = ff_inlink_check_available_samples(af_ctx(h)->inputs[i], (int)n);
    return true;
}
bool vafir_mark_ir_end(uint64_t h, uint64_t ir) { af_state(h)->eof_coeffs[ir] = 1; return true; }
bool vafir_ask(uint64_t h, uint64_t i) { ff_inlink_request_frame(af_ctx(h)->inputs[i]); return true; }
bool vafir_wanted(uint64_t h, uint64_t *yes) { *yes = ff_outlink_frame_wanted(af_ctx(h)->outputs[0]); return true; }
bool vafir_too_long(uint64_t h, uint64_t count, uint64_t limit)
{
    av_log(af_ctx(h), AV_LOG_ERROR, "Too big number of coefficients: %d > %d.\n", (int)count, (int)limit);
    return true;
}
bool vafir_convert(uint64_t h, uint64_t ir, uint64_t *rc) { *rc = convert_coeffs(af_ctx(h), ir); return true; }
bool vafir_consume(uint64_t h, uint64_t samples, uint64_t *raw, uint64_t *rc)
{
    AVFrame *frame = NULL;
    *rc = ff_inlink_consume_samples(af_ctx(h)->inputs[0], (int)samples, (int)samples, &frame);
    *raw = (uintptr_t)frame;
    return true;
}
bool vafir_frame(uint64_t h, uint64_t raw, uint64_t *out)
{
    const AVFrame *input = (const AVFrame *)(uintptr_t)raw;
    *out = (uintptr_t)ff_get_audio_buffer(af_ctx(h)->outputs[0], input->nb_samples);
    return *out != 0;
}
bool vafir_begin(uint64_t h, uint64_t raw, uint64_t output, uint64_t *channels, uint64_t *threads)
{
    AudioFIRContext *s = af_state(h);
    AVFrame *in = (AVFrame *)(uintptr_t)raw, *out = (AVFrame *)(uintptr_t)output;
    av_frame_copy_props(out, in);
    out->pts = s->pts = in->pts;
    s->in = in;
    *channels = out->ch_layout.nb_channels; *threads = ff_filter_get_nb_threads(af_ctx(h));
    return true;
}
bool vafir_execute(uint64_t h, uint64_t out, uint64_t count)
{
    return ff_filter_execute(af_ctx(h), fir_channels, (AVFrame *)(uintptr_t)out, NULL, count) >= 0;
}
bool vafir_clear(uint64_t h)
{
    AudioFIRContext *s = af_state(h);
    s->prev_is_disabled = af_ctx(h)->is_disabled; s->in = NULL;
    return true;
}
bool vafir_free(uint64_t raw) { AVFrame *frame = (AVFrame *)(uintptr_t)raw; av_frame_free(&frame); return true; }
bool vafir_send(uint64_t h, uint64_t raw, uint64_t *rc)
{
    *rc = ff_filter_frame(af_ctx(h)->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}
bool vafir_switch(uint64_t h, uint64_t *selected, uint64_t *previous, uint64_t *loading)
{
    const AudioFIRContext *s = af_state(h);
    *selected = s->selir; *previous = s->prev_selir; *loading = s->loading[0];
    return true;
}
bool vafir_ready(uint64_t h) { ff_filter_set_ready(af_ctx(h), 10); return true; }
bool vafir_ack(uint64_t h, uint64_t i, uint64_t *changed, uint64_t *code, uint64_t *pts)
{
    int status = 0; int64_t time = 0;
    *changed = ff_inlink_acknowledge_status(af_ctx(h)->inputs[i], &status, &time);
    *code = status; *pts = time;
    return true;
}
bool vafir_end(uint64_t h, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(af_ctx(h)->outputs[0], (int)status, (int64_t)pts);
    return true;
}
static int activate(AVFilterContext *ctx)
{
    const AudioFIRContext *s = ctx->priv;
    uint64_t rc;
    return vive_afir_activate((uintptr_t)ctx, s->nb_irs, s->selir, s->ir_load, s->min_part_size,
                              av_float2int(s->max_ir_len), ctx->outputs[0]->sample_rate, AVERROR_EOF,
                              FFERROR_NOT_READY, AVERROR(EINVAL), AVERROR(ENOMEM), &rc)
           ? (int)(int64_t)rc : AVERROR_BUG;
}
