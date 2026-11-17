/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LOSSLESS_AUDIODSP_H
#define VIVE_LOSSLESS_AUDIODSP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ll_madd(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
