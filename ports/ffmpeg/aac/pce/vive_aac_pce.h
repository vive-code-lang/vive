/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PCE_H
#define VIVE_AAC_PCE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_pce_layout(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
