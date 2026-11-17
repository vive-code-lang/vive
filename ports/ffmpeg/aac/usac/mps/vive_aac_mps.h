/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_MPS_H
#define VIVE_AAC_MPS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_mps_pcm_width(uint64_t, uint64_t, uint64_t *);
bool vive_aac_mps_reshape(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_mps_ec_data(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *);
bool vive_aac_mps_freq_strides(uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t *);
bool vive_aac_mps_map_indices(uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t *);
#endif
