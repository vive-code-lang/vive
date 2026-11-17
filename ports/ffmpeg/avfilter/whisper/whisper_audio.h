/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg Whisper filter, Copyright (c) 2025 Vittorio Palmisano. */
#include "libavutil/intfloat.h"

bool vwa_state(uint64_t h, uint64_t *fill, uint64_t *scan)
{
    WhisperContext *s = vws_state(h);
    *fill = s->audio_buffer_fill_size; *scan = s->audio_buffer_vad_size;
    return true;
}
bool vwa_copy(uint64_t h, uint64_t raw, uint64_t start, uint64_t used, uint64_t n)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)raw;
    WhisperContext *s = vws_state(h);
    return vive_whisper_audio_copy(f->data[0], (size_t)f->nb_samples * sizeof(float),
                                (uint8_t *)s->audio_buffer, (size_t)s->audio_buffer_queue_size * sizeof(float),
                                start, used, n);
}
bool vwa_count(uint64_t h, uint64_t n) { vws_state(h)->audio_buffer_fill_size = (int)n; return true; }
bool vwa_scan(uint64_t h, uint64_t n) { vws_state(h)->audio_buffer_vad_size = (int)n; return true; }
bool vwa_ticks(uint64_t h, uint64_t n, uint64_t *ticks)
{
    const AVFilterLink *in = vws_ctx(h)->inputs[0];
    *ticks = av_rescale_q(n, (AVRational){ 1, in->sample_rate }, in->time_base);
    return true;
}
bool vwa_clock_ms(uint64_t h, uint64_t pts, uint64_t *ms)
{
    const AVRational tb = vws_ctx(h)->inputs[0]->time_base;
    *ms = av_rescale_q((int64_t)pts, (AVRational){ 1000, 1 }, av_inv_q(tb));
    return true;
}
bool vwa_began(uint64_t h, uint64_t ms) { vws_state(h)->audio_buffer_start_ms = (int64_t)ms; return true; }
bool vwa_detect(uint64_t h, uint64_t n, uint64_t *table)
{
    WhisperContext *s = vws_state(h);
    *table = (uintptr_t)whisper_vad_segments_from_samples(s->ctx_vad, s->vad_params, s->audio_buffer, (int)n);
    return true;
}
bool vwa_regions(uint64_t t, uint64_t *count)
{
    *count = whisper_vad_segments_n_segments((struct whisper_vad_segments *)(uintptr_t)t);
    return true;
}
bool vwa_bounds(uint64_t t, uint64_t last, uint64_t *first, uint64_t *end)
{
    struct whisper_vad_segments *regions = (struct whisper_vad_segments *)(uintptr_t)t;
    *first = av_float2int(whisper_vad_segments_get_segment_t0(regions, 0));
    *end = av_float2int(whisper_vad_segments_get_segment_t1(regions, (int)last));
    return true;
}
bool vwa_free_regions(uint64_t t) { whisper_vad_free_segments((struct whisper_vad_segments *)(uintptr_t)t); return true; }
bool vwa_vad_error(uint64_t h) { av_log(vws_ctx(h), AV_LOG_ERROR, "failed to detect VAD\n"); return true; }
bool vwa_report(uint64_t h, uint64_t n, uint64_t first, uint64_t end, uint64_t filled)
{
    av_log(vws_ctx(h), AV_LOG_INFO,
           "VAD detected %d segments, start: %.0f ms, end: %.0f ms (buffer: %d ms)\n", (int)n,
           (double)av_int2float((uint32_t)first), (double)av_int2float((uint32_t)end),
           (int)(1000 * filled / WHISPER_SAMPLE_RATE));
    return true;
}
static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    AVFilterContext *ctx = in->dst;
    WhisperContext *s = ctx->priv;
    uint64_t code;
    if (!vive_whisper_audio_frame((uintptr_t)ctx, (uintptr_t)frame, frame->nb_samples, s->audio_buffer_queue_size,
                               s->ctx_vad != NULL, s->vad_min_speech_duration, s->vad_min_silence_duration,
                               WHISPER_SAMPLE_RATE, AV_TIME_BASE, frame->pts, &code)) {
        av_frame_free(&frame);
        return AVERROR_BUG;
    }
    return (int)code;
}
