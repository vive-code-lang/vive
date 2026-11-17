/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_RAW_PROBE_H
#define VIVE_H26X_RAW_PROBE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_avc_raw_probe(const uint8_t *src, size_t bytes, uint8_t *ids, size_t id_bytes,
                        uint64_t n, uint64_t ext, uint64_t *score, uint64_t *sps,
                        uint64_t *pps, uint64_t *idr, uint64_t *slices, uint64_t *reserved);
bool vive_h26x_wide_raw_probe(const uint8_t *src, size_t bytes, uint64_t n, uint64_t ext,
                              uint64_t vvc, uint64_t *score);
#endif
