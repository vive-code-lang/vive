/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VORBIS_DEC_RESIDUE_ABI_H
#define VIVE_VORBIS_DEC_RESIDUE_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vdr_read_symbol(uint64_t, uint64_t, uint64_t *);
bool vdr_vector_dimension(uint64_t, uint64_t, uint64_t *);
bool vdr_bits_left(uint64_t, uint64_t *);
bool vdr_add_vector(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdr_report(uint64_t, uint64_t, uint64_t);
bool vive_vdr_decode(uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                     const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t *);
#endif
