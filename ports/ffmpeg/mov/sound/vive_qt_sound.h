/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_QT_SOUND_H
#define VIVE_QT_SOUND_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_qt_unrepresentable_rate(uint64_t wire, uint64_t *rate);

bool vive_qt_sound_extent(const uint8_t *base, size_t base_size, const uint8_t *brands, size_t brands_size,
                          uint64_t isom, uint64_t stsd, uint64_t *length);
bool vive_qt_sound_read(const uint8_t *src, size_t size, uint64_t length,
                        uint64_t *vendor, uint64_t *cid, uint64_t *rate, uint64_t *channels,
                        uint64_t *depth, uint64_t *flags, uint64_t *samples, uint64_t *bytes);
bool vive_qt_sound_write(uint8_t *dst, size_t capacity, uint64_t tag, uint64_t timescale, uint64_t rate,
                         uint64_t channels, uint64_t bits, uint64_t flags, uint64_t vbr, uint64_t frame,
                         uint64_t block, uint64_t packet, uint64_t *version, uint64_t *entry, uint64_t *used);
#endif
