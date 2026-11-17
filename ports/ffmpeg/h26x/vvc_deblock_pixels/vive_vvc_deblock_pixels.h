/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DEBLOCK_PIXELS_H
#define VIVE_VVC_DEBLOCK_PIXELS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_deblock_window(const uint8_t *tc, size_t tc_bytes, const uint8_t *p, size_t p_count,
                             const uint8_t *q, size_t q_count, uint64_t across, uint64_t along,
                             uint64_t depth, uint64_t big, uint64_t chroma, uint64_t mode,
                             uint64_t *lower, uint64_t *length);

bool vive_vvc_deblock(uint8_t *plane, size_t plane_bytes, const uint8_t *beta, size_t beta_bytes,
                      const uint8_t *tc, size_t tc_bytes, const uint8_t *no_p, size_t no_p_count,
                      const uint8_t *no_q, size_t no_q_count, const uint8_t *p, size_t p_count,
                      const uint8_t *q, size_t q_count, uint64_t origin, uint64_t across, uint64_t along,
                      uint64_t depth, uint64_t big, uint64_t chroma, uint64_t mode);

bool vive_vvc_ladf(const uint8_t *plane, size_t length, uint64_t origin, uint64_t across, uint64_t along,
                   uint64_t depth, uint64_t big, uint64_t *level);
#endif
