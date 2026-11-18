/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_DEMUX_FIELDS_QUEUE_ABI_H
#define VIVE_FORMAT_DEMUX_FIELDS_QUEUE_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_dmq_next(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dmq_insert(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_dmq_select(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dmq_reorder(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_dmq_timestamps(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_dmq_durations(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_dmq_heads(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dmq_entry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_dmq_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_dmq_history(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_dmq_history_set(uint64_t, uint64_t, uint64_t);
bool ff_vive_dmq_audio(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_dmq_delay(uint64_t, uint64_t *);
bool ff_vive_dmq_guessed(uint64_t, uint64_t *);
bool ff_vive_dmq_reorder(uint64_t, uint64_t, uint64_t);
bool ff_vive_dmq_discard(uint64_t, uint64_t *);
bool ff_vive_dmq_log(uint64_t, uint64_t, uint64_t);
#endif
