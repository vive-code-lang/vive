/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JPEGLS_STATE_H
#define VIVE_JPEGLS_STATE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_parameters(uint64_t maxval, uint64_t near_loss, uint64_t *twonear, uint64_t *range,
                         uint64_t *qbpp, uint64_t *bpp, uint64_t *limit, uint64_t *seed);
bool vive_jls_contexts(uint8_t *sums, size_t ns, uint8_t *biases, size_t nb,
                       uint8_t *corrections, size_t nc, uint8_t *counts, size_t nn,
                       uint8_t *runs, size_t nr, uint64_t big, uint64_t seed);
bool vive_jls_reset(uint64_t bpp, uint64_t near_loss, uint64_t all, uint64_t maximum,
                    uint64_t first, uint64_t second, uint64_t third, uint64_t reset,
                    uint64_t *maxval, uint64_t *t1, uint64_t *t2, uint64_t *t3, uint64_t *period);
#endif
#endif
