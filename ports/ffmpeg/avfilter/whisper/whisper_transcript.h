/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg Whisper filter, Copyright (c) 2025 Vittorio Palmisano. */
#ifndef VIVE_WHISPER_TRANSCRIPT_H
#define VIVE_WHISPER_TRANSCRIPT_H
#include <locale.h>
#include "libavutil/intfloat.h"
#include "whisper_transcript_api.h"

typedef struct WhisperRecord {
    size_t offset, length;
    int64_t index, start, stop;
} WhisperRecord;

typedef struct WhisperTranscript {
    AVFilterContext *ctx;
    WhisperContext *s;
    AVFrame *frame;
    uint8_t *text, *line;
    size_t text_capacity, line_capacity;
    WhisperRecord *records;
} WhisperTranscript;

static WhisperTranscript *wtr(uint64_t h) { return (WhisperTranscript *)(uintptr_t)h; }

bool wtr_begin(uint64_t h, uint64_t start, uint64_t count, uint64_t filled, uint64_t duration)
{
    av_log(wtr(h)->ctx, AV_LOG_INFO,
           "run transcription at %" PRId64 " ms, %d/%d samples (%.2f seconds)...\n",
           (int64_t)start, (int)count, (int)filled, av_int2float(duration));
    return true;
}
bool wtr_infer(uint64_t h, uint64_t strategy, uint64_t flags, uint64_t max_len, uint64_t tokens,
               const uint8_t *samples, size_t bytes, uint64_t *status)
{
    WhisperTranscript *t = wtr(h);
    struct whisper_full_params p = whisper_full_default_params((enum whisper_sampling_strategy)strategy);
    p.language = t->s->language;
    p.n_threads = ff_filter_get_nb_threads(t->ctx);
    p.print_special = flags & 1;
    p.print_progress = flags & 2;
    p.print_realtime = flags & 4;
    p.print_timestamps = flags & 8;
    p.max_len = max_len;
    p.token_timestamps = tokens;
    *status = whisper_full(t->s->ctx_wsp, p, (const float *)samples, bytes / sizeof(float)) ? AVERROR(EIO) : 0;
    return true;
}
bool wtr_failed(uint64_t h)
{
    av_log(wtr(h)->ctx, AV_LOG_ERROR, "Failed to process audio with whisper.cpp\n");
    return true;
}
bool wtr_segments(uint64_t h, uint64_t *count)
{
    *count = whisper_full_n_segments(wtr(h)->s->ctx_wsp);
    return true;
}
bool wtr_clean(uint64_t h, uint64_t index, uint64_t used, uint64_t split,
               uint64_t *length, uint64_t *status)
{
    WhisperTranscript *t = wtr(h);
    const char *text = whisper_full_get_segment_text(t->s->ctx_wsp, index);
    size_t n = strlen(text);
    *length = 0;
    *status = AVERROR(ENOMEM);
    if (n >= SIZE_MAX - used)
        return true;
    if (used + n + 1 > t->text_capacity) {
        uint8_t *next = av_realloc(t->text, used + n + 1);
        if (!next)
            return true;
        t->text = next;
        t->text_capacity = used + n + 1;
    }
    *status = 0;
    return vive_whisper_clean((const uint8_t *)text, n, t->text + used, n + 1, split, length);
}
bool wtr_times(uint64_t h, uint64_t i, uint64_t *start, uint64_t *stop, uint64_t *turn)
{
    struct whisper_context *ctx = wtr(h)->s->ctx_wsp;
    *turn = whisper_full_get_segment_speaker_turn_next(ctx, i);
    *start = whisper_full_get_segment_t0(ctx, i);
    *stop = whisper_full_get_segment_t1(ctx, i);
    return true;
}
bool wtr_log_segment(uint64_t h, uint64_t offset, uint64_t start, uint64_t stop, uint64_t turn)
{
    WhisperTranscript *t = wtr(h);
    av_log(t->ctx, AV_LOG_DEBUG, "  [%" PRId64 "-%" PRId64 "%s]: \"%s\"\n",
           (int64_t)start, (int64_t)stop, turn ? " (turn)" : "", (const char *)t->text + offset);
    return true;
}
bool wtr_remember(uint64_t h, uint64_t total, uint64_t slot, uint64_t off, uint64_t len,
                  uint64_t index, uint64_t start, uint64_t stop, uint64_t *status)
{
    WhisperTranscript *t = wtr(h);
    if (!t->records)
        t->records = av_malloc_array(total, sizeof(*t->records));
    *status = t->records ? 0 : AVERROR(ENOMEM);
    if (t->records)
        t->records[slot] = (WhisperRecord){ off, len, (int64_t)index, (int64_t)start, (int64_t)stop };
    return true;
}
bool wtr_reserve(uint64_t h, uint64_t bytes, uint64_t *status)
{
    WhisperTranscript *t = wtr(h);
    t->line = av_malloc(bytes);
    t->line_capacity = bytes;
    *status = t->line ? 0 : AVERROR(ENOMEM);
    return true;
}
bool wtr_metadata(uint64_t h, uint64_t micros, uint64_t *status)
{
    WhisperTranscript *t = wtr(h);
    AVDictionary *updated = NULL;
    const char *separator = localeconv()->decimal_point;
    size_t sep_len = strlen(separator);
    /* A word needs at most 20 integer digits, then six fractional digits. */
    size_t size = 20 + sep_len + 6 + 1;
    uint8_t *duration = av_malloc(size);
    uint64_t written;
    int rc;
    if (!duration) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    if (!vive_whisper_duration_text((const uint8_t *)separator, sep_len, duration, size, micros, &written)) {
        av_free(duration);
        return false;
    }
    rc = av_dict_copy(&updated, t->frame->metadata, AV_DICT_MULTIKEY);
    if (rc >= 0)
        rc = av_dict_set(&updated, "lavfi.whisper.text", (const char *)t->text, 0);
    if (rc >= 0)
        rc = av_dict_set(&updated, "lavfi.whisper.duration", (char *)duration, 0);
    av_free(duration);
    if (rc >= 0) {
        av_dict_free(&t->frame->metadata);
        t->frame->metadata = updated;
    } else
        av_dict_free(&updated);
    *status = rc;
    return true;
}
bool wtr_emit(uint64_t h, uint64_t slot, uint64_t mode)
{
    WhisperTranscript *t = wtr(h);
    const WhisperRecord *rec = t->records + slot;
    uint64_t written;
    if (!vive_whisper_record(t->text + rec->offset, rec->length, t->line, t->line_capacity,
                             mode, rec->index, rec->start, rec->stop, &written))
        return false;
    for (size_t offset = 0; offset < written;) {
        int n = FFMIN(written - offset, INT_MAX);
        avio_write(t->s->avio_context, t->line + offset, n);
        offset += n;
    }
    return true;
}
bool wtr_commit(uint64_t h, uint64_t fill, uint64_t start, uint64_t index)
{
    WhisperContext *s = wtr(h)->s;
    s->audio_buffer_fill_size = s->audio_buffer_vad_size = fill;
    s->audio_buffer_start_ms = (int64_t)start;
    s->index = (int)index;
    return true;
}
static int run_transcription(AVFilterContext *ctx, AVFrame *frame, int samples)
{
    WhisperContext *s = ctx->priv;
    WhisperTranscript t = { .ctx = ctx, .s = s, .frame = frame };
    size_t format_len = s->avio_context ? strlen(s->format) : 0;
    uint64_t status;
    bool ok = vive_whisper_transcribe((uint8_t *)s->audio_buffer, (size_t)s->audio_buffer_fill_size * sizeof(float),
                                      (const uint8_t *)s->format, format_len,
                                      (uintptr_t)&t, (uint64_t)(int64_t)samples, s->audio_buffer_fill_size,
                                      s->audio_buffer_start_ms, (uint64_t)(int64_t)s->index, s->max_len,
                                      WHISPER_SAMPLE_RATE, !!s->ctx_wsp, !!s->avio_context, &status);
    av_free(t.records);
    av_free(t.line);
    av_free(t.text);
    return ok ? (int)status : AVERROR_BUG;
}
#endif
