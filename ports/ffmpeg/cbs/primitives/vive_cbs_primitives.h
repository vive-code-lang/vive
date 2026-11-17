/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_PRIMITIVES_H
#define VIVE_CBS_PRIMITIVES_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_cbs_scalar_read(const uint8_t *data, size_t bytes, uint64_t pos, uint64_t limit,
                          uint64_t width, uint64_t sign, uint64_t min, uint64_t max,
                          uint64_t *value, uint64_t *outcome);
bool vive_cbs_scalar_write(uint64_t value, uint64_t width, uint64_t available,
                           uint64_t sign, uint64_t simple, uint64_t min, uint64_t max,
                           uint64_t *field, uint64_t *outcome);
bool vive_cbs_trace_name(const uint8_t *path, size_t namesize, const uint8_t *indices,
                         size_t index_bytes, uint64_t big, uint64_t length, uint8_t *dst,
                         size_t capacity, uint64_t *padding);
bool vive_cbs_trace_bits(const uint8_t *data, size_t bytes, uint64_t endpoint, uint64_t cap,
                         uint64_t length, uint64_t written, uint8_t *dst, size_t capacity,
                         uint64_t *start);
#endif
