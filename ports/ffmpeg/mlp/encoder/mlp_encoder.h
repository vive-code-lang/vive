/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MLP_ENCODER_H
#define VIVE_MLP_ENCODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mlp_encode_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mlp_plane_mask(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mlp_zero_shift(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_shift_plane(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mlp_coeff_width(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mlp_encode_noise(uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mlp_choose_offsets(const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t);
#endif
