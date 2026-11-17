/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RA144_DECODER_EXPORTS_H
#define VIVE_RA144_DECODER_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ra144_receive(uint64_t job, uint64_t size, uint64_t invalid, uint64_t *status, uint64_t *got);
bool vive_ra144_samples(uint64_t job, const uint8_t *src, size_t size, uint8_t *state, size_t state_bytes,
                        uint8_t *coefs, size_t coefs_bytes, uint8_t *rms, size_t rms_bytes,
                        uint8_t *refl, size_t refl_bytes, uint8_t *scratch, size_t scratch_bytes,
                        uint8_t *pcm, size_t capacity, uint64_t big, uint64_t trap);
#endif
bool ff_vive_ra144_decoder_note(uint64_t, uint64_t, uint64_t);
bool ff_vive_ra144_decoder_frame(uint64_t, uint64_t, uint64_t *);
#endif
