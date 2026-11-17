/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AUDIO_QUEUE_H
#define VIVE_AUDIO_QUEUE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_audio_queue_open(uint64_t job, uint64_t delay);
bool vive_audio_queue_close(uint64_t job, uint64_t count);
bool vive_audio_queue_append(uint64_t job, uint8_t *data, size_t size, uint64_t stride,
                             uint64_t duration_offset, uint64_t be, uint64_t count,
                             uint64_t delay, uint64_t remaining, uint64_t samples, uint64_t pts);
bool vive_audio_queue_remove(uint64_t job, uint8_t *data, size_t size, uint64_t stride,
                             uint64_t duration_offset, uint64_t be, uint64_t count,
                             uint64_t allocated, uint64_t delay, uint64_t remaining, uint64_t requested);
bool ff_vive_aq_state(uint64_t job, uint64_t delay, uint64_t samples, uint64_t count);
bool ff_vive_aq_drop(uint64_t job);
bool ff_vive_aq_log(uint64_t job, uint64_t kind, uint64_t value);
bool ff_vive_aq_samples(uint64_t job, uint64_t timestamp, uint64_t *samples);
bool ff_vive_aq_output(uint64_t job, uint64_t field, uint64_t samples);
#endif
