/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_SLICE_REFS_H
#define VIVE_HEVC_SLICE_REFS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_hevc_slice_weights(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_hevc_slice_long_term(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
