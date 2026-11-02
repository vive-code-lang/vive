/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LATM_H
#define VIVE_LATM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_latm_config(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_latm_input(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_latm_filter(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_latm_frame(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                     uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *, uint64_t *, uint64_t *);
#endif
