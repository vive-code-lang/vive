/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ER_MOTION_API_H
#define VIVE_FFMPEG_ER_MOTION_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool verm_current_vector(uint64_t, uint64_t);
bool verm_decode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool verm_decode_score(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool verm_errors(uint64_t, uint64_t, uint64_t *);
bool verm_grid(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool verm_index(uint64_t, uint64_t, uint64_t *);
bool verm_next(uint64_t, uint64_t *, uint64_t *);
bool verm_previous(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool verm_reference_vector(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool verm_result_vector(uint64_t, uint64_t *, uint64_t *);
bool verm_sad(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool verm_store_ref(uint64_t, uint64_t, uint64_t);
bool verm_store_vector(uint64_t, uint64_t, uint64_t);
bool verm_strategy(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool verm_type(uint64_t, uint64_t, uint64_t *);
bool verm_wait_frame(uint64_t, uint64_t);
bool verm_wait_progress(uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_er_motion_guess(uint64_t, uint8_t *, size_t, uint8_t *, size_t);
bool vive_er_motion_intra(uint64_t, uint64_t *);
bool vive_er_motion_score(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
