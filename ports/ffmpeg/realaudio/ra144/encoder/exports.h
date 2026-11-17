/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RA144_ENCODER_EXPORTS_H
#define VIVE_RA144_ENCODER_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ra144_submit(uint64_t job, uint64_t drained, uint64_t supplied,
                       uint64_t *status, uint64_t *got, uint64_t *last);
bool vive_ra144_encode(uint8_t *state, size_t state_size,
                       uint8_t *held, size_t held_size, const uint8_t *pcm, size_t pcm_size,
                       uint8_t *packet, size_t packet_size, uint8_t *lls, size_t lls_size,
                       uint8_t *window, size_t window_size, uint8_t *scratch, size_t scratch_size,
                       uint64_t count, uint64_t big, uint64_t arithmetic, uint64_t celp_schedule,
                       uint64_t trap, uint64_t *warnings);
#endif
bool ff_vive_ra144_encoder_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ra144_encoder_analyze(uint64_t, uint64_t *);
bool ff_vive_ra144_encoder_append(uint64_t, uint64_t *);
bool ff_vive_ra144_encoder_remove(uint64_t, uint64_t);
#endif
