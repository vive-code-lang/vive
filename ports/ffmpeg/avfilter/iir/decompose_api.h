/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_IIR_DECOMPOSE_API_H
#define VIVE_FFMPEG_IIR_DECOMPOSE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_iir_normalize(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_iir_transfer(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_iir_sections(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_iir_parallel(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vai_root_report(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
