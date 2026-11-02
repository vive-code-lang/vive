/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CHANNELS_H
#define VIVE_CHANNELS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_channel_parse(const uint8_t *src, size_t size, const uint8_t *names, size_t names_size,
                        uint64_t stride, uint64_t long_max, uint64_t *id, uint64_t *range);
bool vive_channel_text(const uint8_t *names, size_t size, const uint8_t *special, size_t special_size,
                       uint64_t stride, uint64_t detail_offset, uint64_t id, uint8_t *dst,
                       size_t capacity, uint64_t *written);

/* FFmpeg owns the optional custom map. The checked views cover complete records. */
#define VIVE_CHANNEL_VIEW const uint8_t *map, size_t map_size, uint64_t order, uint64_t count, \
                          uint64_t mask, uint64_t stride, uint64_t big
bool vive_channel_at(VIVE_CHANNEL_VIEW, uint64_t index, uint64_t *id);
bool vive_channel_index(VIVE_CHANNEL_VIEW, uint64_t id, uint64_t *index);
bool vive_channel_subset(VIVE_CHANNEL_VIEW, uint64_t wanted, uint64_t *result);
bool vive_channel_valid(VIVE_CHANNEL_VIEW, uint64_t *valid);
bool vive_channel_ambi_order(VIVE_CHANNEL_VIEW, uint64_t *degree);
bool vive_channel_index_string(VIVE_CHANNEL_VIEW, const uint8_t *src, size_t n,
                               const uint8_t *names, size_t names_size, uint64_t catalog_stride,
                               uint64_t long_max, uint64_t name_offset, uint64_t *index, uint64_t *range);
#undef VIVE_CHANNEL_VIEW
bool vive_channel_compare(const uint8_t *a, size_t na, uint64_t order, uint64_t count, uint64_t mask,
                          const uint8_t *b, size_t nb, uint64_t other_order, uint64_t other_count,
                          uint64_t other_mask, uint64_t stride, uint64_t big, uint64_t *different);

#endif
