/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WHISPER_FILTER_H
#define VIVE_WHISPER_FILTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "whisper_audio_api.h"
#include "whisper_transcript_api.h"

bool vive_whisper_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_whisper_close(uint64_t, uint64_t);
bool vive_whisper_formats(uint64_t, uint64_t *);
bool vive_whisper_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *p8, size_t n8, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_whisper_log_level(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vws_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vws_sample_duration(uint64_t, uint64_t *);
bool vws_save_clock(uint64_t, uint64_t);
bool vws_ask(uint64_t);
bool vws_begin_clock(uint64_t);
bool vws_clock(uint64_t, uint64_t *);
bool vws_close_dest(uint64_t);
bool vws_consume(uint64_t, uint64_t *, uint64_t *);
bool vws_destination(uint64_t, uint64_t, uint64_t *);
bool vws_downstream(uint64_t, uint64_t *);
bool vws_end(uint64_t, uint64_t, uint64_t);
bool vws_filter(uint64_t, uint64_t, uint64_t *);
bool vws_floats(uint64_t, uint64_t *);
bool vws_frame_free(uint64_t);
bool vws_free_model(uint64_t);
bool vws_free_queue(uint64_t);
bool vws_free_vad(uint64_t);
bool vws_mark_eof(uint64_t);
bool vws_model(uint64_t);
bool vws_mono(uint64_t, uint64_t *);
bool vws_note(uint64_t, uint64_t);
bool vws_pending(uint64_t, uint64_t *, uint64_t *);
bool vws_queue(uint64_t, uint64_t);
bool vws_rate(uint64_t, uint64_t *);
bool vws_sdk(uint64_t);
bool vws_send(uint64_t, uint64_t, uint64_t *);
bool vws_silent(uint64_t, uint64_t, uint64_t *);
bool vws_stop(uint64_t, uint64_t);
bool vws_tail(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vws_transcribe(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vws_vad(uint64_t, uint64_t, uint64_t, uint64_t);
bool vws_wanted(uint64_t, uint64_t *);
#endif
