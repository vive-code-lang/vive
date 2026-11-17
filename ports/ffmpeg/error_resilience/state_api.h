/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ER_STATE_API_H
#define VIVE_ER_STATE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool veres_count_add(uint64_t, uint64_t);
bool veres_count_load(uint64_t, uint64_t *);
bool veres_count_init(uint64_t, uint64_t);
bool veres_count_store(uint64_t, uint64_t);
bool veres_map(uint64_t, uint64_t);
bool veres_occurred(uint64_t, uint64_t);
bool veres_sad(uint64_t);
bool veres_slice_error(uint64_t);
bool veres_work(uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_er_add_slice(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_er_assign_types(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_er_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_er_motion_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_er_propagate(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_er_retire(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_er_start(uint64_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_er_supported(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
