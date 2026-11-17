/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg Whisper filter, Copyright (c) 2025 Vittorio Palmisano. */
bool vws_downstream(uint64_t h, uint64_t *status) { *status = ff_outlink_get_status(vws_ctx(h)->outputs[0]); return true; }
bool vws_stop(uint64_t h, uint64_t status) { ff_inlink_set_status(vws_ctx(h)->inputs[0], (int)status); return true; }
bool vws_pending(uint64_t h, uint64_t *ended, uint64_t *queued)
{
    *ended = vws_state(h)->eof;
    *queued = ff_inlink_queued_frames(vws_ctx(h)->inputs[0]);
    return true;
}
bool vws_consume(uint64_t h, uint64_t *raw, uint64_t *code)
{
    AVFrame *frame = NULL;
    *code = ff_inlink_consume_frame(vws_ctx(h)->inputs[0], &frame);
    *raw = (uintptr_t)frame;
    return true;
}
bool vws_filter(uint64_t h, uint64_t raw, uint64_t *code)
{
    *code = filter_frame(vws_ctx(h)->inputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}
bool vws_ack(uint64_t h, uint64_t *changed, uint64_t *code, uint64_t *clock)
{
    int status = 0; int64_t pts = 0;
    *changed = ff_inlink_acknowledge_status(vws_ctx(h)->inputs[0], &status, &pts);
    *code = status; *clock = pts;
    return true;
}
bool vws_mark_eof(uint64_t h) { vws_state(h)->eof = 1; return true; }
bool vws_end(uint64_t h, uint64_t code, uint64_t clock)
{
    ff_outlink_set_status(vws_ctx(h)->outputs[0], (int)code, (int64_t)clock);
    return true;
}
bool vws_wanted(uint64_t h, uint64_t *yes) { *yes = ff_outlink_frame_wanted(vws_ctx(h)->outputs[0]); return true; }
bool vws_ask(uint64_t h) { ff_inlink_request_frame(vws_ctx(h)->inputs[0]); return true; }
bool vws_tail(uint64_t h, uint64_t *disabled, uint64_t *filled, uint64_t *pts)
{
    *disabled = vws_ctx(h)->is_disabled; *filled = vws_state(h)->audio_buffer_fill_size;
    *pts = vws_state(h)->next_pts;
    return true;
}
bool vws_silent(uint64_t h, uint64_t pts, uint64_t *raw)
{
    AVFrame *frame = ff_get_audio_buffer(vws_ctx(h)->outputs[0], 1);
    if (!frame) return false;
    av_samples_set_silence(frame->extended_data, 0, 1, frame->ch_layout.nb_channels, frame->format);
    frame->pts = (int64_t)pts;
    *raw = (uintptr_t)frame;
    return true;
}
bool vws_transcribe(uint64_t h, uint64_t frame, uint64_t filled, uint64_t *code)
{
    *code = run_transcription(vws_ctx(h), (AVFrame *)(uintptr_t)frame, (int)filled);
    return true;
}
bool vws_frame_free(uint64_t raw) { AVFrame *f = (AVFrame *)(uintptr_t)raw; av_frame_free(&f); return true; }
bool vws_sample_duration(uint64_t h, uint64_t *step)
{
    AVFilterLink *out = vws_ctx(h)->outputs[0];
    *step = av_rescale_q(1, (AVRational){ 1, out->sample_rate }, out->time_base);
    return true;
}
bool vws_save_clock(uint64_t h, uint64_t pts) { vws_state(h)->next_pts = (int64_t)pts; return true; }
bool vws_send(uint64_t h, uint64_t raw, uint64_t *rc)
{
    *rc = ff_filter_frame(vws_ctx(h)->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}
bool vws_clock(uint64_t h, uint64_t *pts) { *pts = vws_state(h)->next_pts; return true; }
static int activate(AVFilterContext *ctx)
{
    uint64_t code;
    return vive_whisper_activate((uintptr_t)ctx, AVERROR_EOF, FFERROR_NOT_READY, AV_NOPTS_VALUE, AVERROR(ENOMEM), &code)
           ? (int)code : AVERROR_BUG;
}
