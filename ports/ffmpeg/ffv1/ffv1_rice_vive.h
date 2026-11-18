/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFV1_RICE_VIVE_H
#define VIVE_FFV1_RICE_VIVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffv1_rice_put(uint64_t value, uint64_t bits, uint64_t state, uint64_t available,
                        uint64_t *wire, uint64_t *length, uint64_t *next);
bool vive_ffv1_rice_get(const uint8_t *src, size_t bytes, uint64_t start, uint64_t stop,
                        uint64_t bits, uint64_t state, uint64_t *value, uint64_t *consumed, uint64_t *next);
bool vive_ffv1_packet_rice_get(const uint8_t *src, size_t bytes, uint64_t start, uint64_t cursor_limit,
                               uint64_t bits, uint64_t state, uint64_t *value, uint64_t *consumed, uint64_t *next);
#endif
