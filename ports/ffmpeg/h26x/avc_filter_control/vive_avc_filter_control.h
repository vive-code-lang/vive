/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_FILTER_CONTROL_H
#define VIVE_AVC_FILTER_CONTROL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_filter_params(const uint8_t *src, size_t size, uint64_t start, uint64_t limit, uint64_t present,
                            uint64_t *end, uint64_t *mode, uint64_t *alpha, uint64_t *beta,
                            uint64_t *error, uint64_t *first, uint64_t *second);
bool vive_avc_filter_policy(uint64_t discard, uint64_t nal, uint64_t kind, uint64_t ref, uint64_t input,
                            uint64_t workers, uint64_t fast, uint64_t postponed, uint64_t alpha, uint64_t beta,
                            uint64_t cb, uint64_t cr, uint64_t depth, uint64_t *mode, uint64_t *delayed, uint64_t *threshold);
bool vive_avc_slice_queue(uint64_t ctx, uint64_t count, uint64_t width, uint64_t height,
                          uint64_t hw, uint64_t field_or_mbaff, uint64_t *status);
#endif

bool vafq_next(uint64_t ctx, uint64_t index, uint64_t value);
bool vafq_admit(uint64_t ctx, uint64_t last);
bool vafq_origin(uint64_t ctx, uint64_t index, uint64_t *x, uint64_t *y);
bool vafq_clear(uint64_t ctx);
bool vafq_single(uint64_t ctx, uint64_t *status);
bool vafq_parallel(uint64_t ctx, uint64_t count);
bool vafq_master(uint64_t ctx, uint64_t index);
bool vafq_delayed(uint64_t ctx, uint64_t *yes);
bool vafq_rectangle(uint64_t ctx, uint64_t index, uint64_t *x, uint64_t *y,
                    uint64_t *endx, uint64_t *endy);
bool vafq_filter(uint64_t ctx, uint64_t index, uint64_t y, uint64_t start, uint64_t end);
bool vafq_consumed(uint64_t ctx);
#endif
