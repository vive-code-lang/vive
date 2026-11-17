/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_TX_MAPS_H
#define VIVE_FFMPEG_TX_MAPS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_tx_map_pfa(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_map_factors(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_tx_map_compound(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_map_radix(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_map_inplace(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_tx_map_parity(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_map_identity_or_reverse(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_map_invert(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
#endif
