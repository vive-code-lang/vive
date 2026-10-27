/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MOV_SAMPLE_SIZES_H
#define VIVE_MOV_SAMPLE_SIZES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_mov_unpack_sizes(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
