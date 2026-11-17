/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFV1_ROWS_H
#define VIVE_FFV1_ROWS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffv1_packet_slice_count(const uint8_t *, size_t, uint64_t ec, uint64_t limit, uint64_t *count);
bool vive_ffv1_packet_slice(const uint8_t *, size_t, uint64_t index, uint64_t version, uint64_t ec,
                            uint64_t *start, uint64_t *total);
bool vive_ffv1_slice_crc(const uint8_t *, size_t, uint64_t size, uint64_t ref, uint64_t *crc);
bool vive_ffv1_slice_count(const uint8_t *, size_t, uint64_t version, uint64_t ec, uint64_t limit, uint64_t *count);
bool vive_ffv1_slice_tail(const uint8_t *, size_t, uint64_t end, uint64_t index, uint64_t version, uint64_t ec,
                         uint64_t *start, uint64_t *total, uint64_t *payload);
bool vive_ffv1_slice_seal(uint8_t *, size_t, uint64_t payload, uint64_t index, uint64_t version, uint64_t ec,
                         uint64_t ref, uint64_t *used);
bool vive_ffv1_range_predict(const uint8_t *, size_t, uint64_t big, uint64_t left, uint64_t lt, uint64_t top,
                    uint64_t rt, uint64_t ll, uint64_t tt, uint64_t *prediction, uint64_t *context, uint64_t *sign);
bool vive_ffv1_range_difference(uint64_t sample, uint64_t pred, uint64_t sign, uint64_t bits, uint64_t *diff);
bool vive_ffv1_range_restore(uint64_t residual, uint64_t pred, uint64_t sign, uint64_t bits, uint64_t *sample);
bool vive_ffv1_line_put(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        uint8_t *, size_t, uint8_t *, size_t, uint64_t w, uint64_t cell, uint64_t big, uint64_t bits,
                        uint64_t start, uint64_t run, uint64_t *end, uint64_t *next, uint64_t *symbols);
bool vive_ffv1_line_get(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        const uint8_t *, size_t, uint64_t w, uint64_t cell, uint64_t big, uint64_t bits,
                        uint64_t start, uint64_t stop, uint64_t run, uint64_t *end, uint64_t *next, uint64_t *symbols);
bool vive_ffv1_packet_line_get(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                              const uint8_t *, size_t, uint64_t w, uint64_t cell, uint64_t big, uint64_t bits,
                              uint64_t start, uint64_t stop, uint64_t cursor_limit, uint64_t run,
                              uint64_t *end, uint64_t *next, uint64_t *symbols, uint64_t *complete);
#endif
