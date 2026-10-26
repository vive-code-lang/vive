/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_PNG_H
#define VIVE_PNG_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_png_unfilter(const uint8_t *, size_t, const uint8_t *, size_t,
                       uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_png_unfilter_inplace(const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t *);
#endif
