/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_USAC_H
#define VIVE_FFMPEG_USAC_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
/* GetBitContext allows peeking FFmpeg's physical padding and caps only its next cursor. */
#define VIVE_USAC_BITS(gb) (gb)->buffer, (((gb)->size_in_bits + (size_t)7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE)
#define VIVE_USAC_CAP(gb) (UNCHECKED_BITSTREAM_READER ? UINT64_MAX : (uint64_t)(gb)->size_in_bits_plus8)

bool vive_usac_ac_context(const uint8_t *history, size_t history_bytes, const uint8_t *current,
                          size_t current_bytes, uint64_t previous, uint64_t index, uint64_t *context,
                          uint64_t *next);
bool vive_usac_ac_decode(const uint8_t *src, size_t src_bytes, const uint8_t *cdf, size_t cdf_bytes,
                         uint64_t start, uint64_t cap, uint64_t big, uint64_t first, uint64_t last,
                         uint64_t old_value, uint64_t *symbol, uint64_t *lower, uint64_t *upper,
                         uint64_t *value, uint64_t *next);
bool vive_usac_ac_finish(uint8_t *history, size_t history_bytes, uint64_t offset, uint64_t size);
bool vive_usac_ac_init(const uint8_t *src, size_t src_bytes, uint64_t start, uint64_t cap,
                       uint64_t *value, uint64_t *next);
bool vive_usac_ac_map(uint8_t *history, size_t history_bytes, uint8_t *current, size_t current_bytes,
                      uint64_t previous, uint64_t size, uint64_t reset, uint64_t *context);
bool vive_usac_ac_model(const uint8_t *hashes, size_t hashes_bytes, const uint8_t *fallback,
                        size_t fallback_bytes, uint64_t key, uint64_t big, uint64_t *model);
bool vive_usac_ac_update(uint8_t *history, size_t history_bytes, uint8_t *current, size_t current_bytes,
                         uint64_t index, uint64_t a, uint64_t b);
bool vive_usac_lpd_fac(const uint8_t *src, size_t src_bytes, uint8_t *kv, size_t kv_bytes,
                       uint64_t start, uint64_t cap, uint64_t use_gain, uint64_t length,
                       uint64_t old_gain, uint64_t big, uint64_t *gain, uint64_t *next,
                       uint64_t *status);
bool vive_usac_lpd_header(const uint8_t *src, size_t src_bytes, uint64_t start, uint64_t cap,
                          uint64_t length, uint64_t old_last, uint64_t *acelp, uint64_t *mode,
                          uint64_t *bpf, uint64_t *previous, uint64_t *fac, uint64_t *last,
                          uint64_t *fac_length, uint64_t *next);
bool vive_usac_spectral(const uint8_t *src, size_t src_bytes, const uint8_t *hashes,
                        size_t hashes_bytes, const uint8_t *models, size_t models_bytes,
                        const uint8_t *msb, size_t msb_bytes, const uint8_t *lsb, size_t lsb_bytes,
                        uint8_t *coef, size_t coef_bytes, uint8_t *history, size_t history_bytes,
                        uint8_t *current, size_t current_bytes, uint64_t start, uint64_t cap,
                        uint64_t big, uint64_t previous_size, uint64_t size, uint64_t length,
                        uint64_t reset, uint64_t *next, uint64_t *context, uint64_t *reason);
#include <math.h>
#include <string.h>
#include "vive_usac_reconstruction.h"
static inline bool ff_vive_usac_spectral_power(uint64_t a, uint64_t *out)
{
    float value = (double)a * cbrt((double)a);
    uint32_t bits;
    memcpy(&bits, &value, sizeof(bits));
    *out = bits;
    return true;
}
#endif
