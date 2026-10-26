/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_BSF_H
#define VIVE_FFMPEG_BSF_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_bsf_chomp(const uint8_t *, size_t, uint64_t *);
bool vive_bsf_prefix(const uint8_t *, size_t, uint64_t, uint64_t, const uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_bsf_prepend(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
#endif
