/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_WINDOWS_H
#define VIVE_AAC_WINDOWS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_window_stride(uint64_t, uint64_t *);
bool vive_aac_window_float(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_aac_float_window_transform(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool ff_aac_float_window_mix(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_eld_float(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_window_fixed(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_aac_fixed_window_transform(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool ff_aac_fixed_window_mix(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_eld_fixed(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_clip_output(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
