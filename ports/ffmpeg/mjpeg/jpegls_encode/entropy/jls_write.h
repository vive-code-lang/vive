/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JLS_WRITE_H
#define VIVE_JLS_WRITE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_write_regular(uint8_t *dst, size_t size, uint64_t unit, uint64_t cache, uint64_t left,
                            uint64_t a, uint64_t b, uint64_t c, uint64_t n, uint64_t reset,
                            uint64_t step, uint64_t range, uint64_t near, uint64_t limit,
                            uint64_t escape, uint64_t residual, uint64_t *used, uint64_t *pending,
                            uint64_t *space, uint64_t *missing, uint64_t *sum, uint64_t *bias,
                            uint64_t *correction, uint64_t *count);
bool vive_jls_write_interrupt(uint8_t *dst, size_t size, uint64_t unit, uint64_t cache, uint64_t left,
                              uint64_t a, uint64_t b, uint64_t n, uint64_t reset, uint64_t kind,
                              uint64_t exponent, uint64_t limit, uint64_t escape, uint64_t residual,
                              uint64_t *used, uint64_t *pending, uint64_t *space, uint64_t *missing,
                              uint64_t *sum, uint64_t *bias, uint64_t *count);
bool vive_jls_write_run(uint8_t *dst, size_t size, uint64_t unit, uint64_t cache, uint64_t left,
                        uint64_t length, uint64_t index, uint64_t trail, uint64_t *used,
                        uint64_t *pending, uint64_t *space, uint64_t *missing, uint64_t *next);
bool vive_jls_write_finish(uint8_t *dst, size_t size, uint64_t unit, uint64_t cache, uint64_t left,
                           uint64_t *written);
#endif
#endif
