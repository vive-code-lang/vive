/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ADX_SURFACE_H
#define VIVE_ADX_SURFACE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_adx_cosine(uint64_t, uint64_t *);
bool vive_adx_lrintf(uint64_t, uint64_t *);
bool vive_adx_encoder_setup(uint64_t, uint64_t *, uint64_t *);
bool vive_adx_encode_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_adx_start_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_adx_coefficients(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_adx_header(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *,
                     uint64_t *, uint64_t *, uint64_t *);
bool vive_adx_packet(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *,
                     uint64_t *, uint64_t *);
bool vive_adx_decode_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_adx_encode_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *, uint64_t *);
bool vive_adx_write_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_adx_write_eof(uint8_t *, size_t);
bool vive_adx_parse(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
