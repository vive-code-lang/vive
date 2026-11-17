/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_ENCODER_API_H
#define VIVE_MPA_ENCODER_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mpa_encode_format(uint64_t rate, uint64_t bitrate, uint64_t channels,
    uint64_t *frequency_index, uint64_t *lsf, uint64_t *bitrate_index, uint64_t *published_bitrate,
    uint64_t *allocation_table, uint64_t *frame_bits, uint64_t *fraction_increment);
bool vive_mpa_encode_tables(uint8_t *window, size_t wn, uint8_t *thresholds, size_t tn,
    uint8_t *gains, size_t gn, uint64_t fixed, uint64_t big);
bool vive_mpa_encode_prepare(const uint8_t *samples, size_t sn, const uint8_t *thresholds, size_t tn,
    uint8_t *factors, size_t fn, uint8_t *codes, size_t cn, uint8_t *tags, size_t an, uint8_t *scores, size_t rn,
    uint64_t channels, uint64_t table, uint64_t frame_bits, uint64_t fraction, uint64_t increment,
    uint64_t big, uint64_t *next_fraction, uint64_t *padded, uint64_t *bytes);
bool vive_mpa_encode_packet(const uint8_t *samples, size_t sn, const uint8_t *gains, size_t gn,
    const uint8_t *factors, size_t fn, const uint8_t *codes, size_t cn, const uint8_t *tags, size_t an,
    uint8_t *dest, size_t dn, uint64_t channels, uint64_t table, uint64_t bitrate, uint64_t frequency,
    uint64_t lsf, uint64_t padded, uint64_t fixed, uint64_t big);
#endif
