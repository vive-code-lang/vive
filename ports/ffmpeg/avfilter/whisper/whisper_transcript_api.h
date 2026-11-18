/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WHISPER_TRANSCRIPT_API_H
#define VIVE_WHISPER_TRANSCRIPT_API_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

bool vive_whisper_transcribe(uint8_t *, size_t, const uint8_t *, size_t,
                             uint64_t host, uint64_t requested, uint64_t filled, uint64_t start,
                             uint64_t index, uint64_t max_len, uint64_t rate, uint64_t model,
                             uint64_t dest, uint64_t *status);
bool vive_whisper_clean(const uint8_t *, size_t, uint8_t *, size_t, uint64_t split, uint64_t *size);
bool vive_whisper_record(const uint8_t *, size_t, uint8_t *, size_t, uint64_t mode,
                         uint64_t index, uint64_t start, uint64_t stop, uint64_t *written);
bool vive_whisper_duration_text(const uint8_t *, size_t, uint8_t *, size_t, uint64_t micros,
                                uint64_t *written);
bool wtr_begin(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool wtr_infer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool wtr_failed(uint64_t);
bool wtr_segments(uint64_t, uint64_t *);
bool wtr_clean(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool wtr_times(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool wtr_log_segment(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool wtr_remember(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool wtr_reserve(uint64_t, uint64_t, uint64_t *);
bool wtr_metadata(uint64_t, uint64_t, uint64_t *);
bool wtr_emit(uint64_t, uint64_t, uint64_t);
bool wtr_commit(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
