/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VORBIS_DEC_FLOOR_ABI_H
#define VIVE_VORBIS_DEC_FLOOR_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vdf_bits(uint64_t decoder, uint64_t width, uint64_t *value);
bool vdf_symbol(uint64_t decoder, uint64_t book, uint64_t *value);
bool vdf_dimensions(uint64_t decoder, uint64_t book, uint64_t *size);
bool vdf_component(uint64_t decoder, uint64_t book, uint64_t at, uint64_t *value);
bool vdf_bad_book(uint64_t decoder);

bool vive_vdf_floor0(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                     const uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vdf_floor1(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                     const uint8_t *, size_t, const uint8_t *, size_t,
                     const uint8_t *, size_t, const uint8_t *, size_t,
                     uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
