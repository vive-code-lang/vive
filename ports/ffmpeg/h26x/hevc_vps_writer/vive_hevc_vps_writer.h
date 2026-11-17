/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_VPS_WRITER_H
#define VIVE_HEVC_VPS_WRITER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_vps_writer_short_word(void);

bool vive_hevc_write_vps(uint64_t id, uint64_t layers, uint64_t sublayers, uint64_t nested,
                         uint64_t ordering, uint64_t max_layer, uint64_t sets, uint64_t timing,
                         uint64_t units, uint64_t scale, uint64_t proportional, uint64_t ticks,
                         uint64_t hrd, uint64_t unit, uint64_t big,
                         const uint8_t *profiles, size_t profiles_size,
                         const uint8_t *profile_flags, size_t profile_count,
                         const uint8_t *level_flags, size_t level_count,
                         const uint8_t *buffering, size_t buffering_size,
                         const uint8_t *reorders, size_t reorders_size,
                         const uint8_t *latencies, size_t latencies_size,
                         uint8_t *dst, size_t capacity, uint64_t *status, uint64_t *written);
#endif
