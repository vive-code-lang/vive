/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_SCALING_H
#define VIVE_HEVC_SCALING_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_scaling_defaults(uint8_t *, size_t, uint8_t *, size_t);
bool vive_hevc_scaling_data(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_hevc_scaling_format(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hevc_scaling_bit(uint64_t, uint64_t *);
bool ff_vive_hevc_scaling_ue(uint64_t, uint64_t *);
bool ff_vive_hevc_scaling_se(uint64_t, uint64_t *);
bool ff_vive_hevc_scaling_delta(uint64_t, uint64_t);
#endif
