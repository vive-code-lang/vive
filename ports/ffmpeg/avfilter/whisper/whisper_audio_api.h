/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WHISPER_AUDIO_API_H
#define VIVE_WHISPER_AUDIO_API_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

bool vive_whisper_audio_copy(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t, uint64_t, uint64_t);
bool vive_whisper_audio_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vwa_began(uint64_t, uint64_t);
bool vwa_bounds(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vwa_clock_ms(uint64_t, uint64_t, uint64_t *);
bool vwa_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwa_count(uint64_t, uint64_t);
bool vwa_detect(uint64_t, uint64_t, uint64_t *);
bool vwa_free_regions(uint64_t);
bool vwa_regions(uint64_t, uint64_t *);
bool vwa_report(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwa_scan(uint64_t, uint64_t);
bool vwa_state(uint64_t, uint64_t *, uint64_t *);
bool vwa_ticks(uint64_t, uint64_t, uint64_t *);
bool vwa_vad_error(uint64_t);
#endif
