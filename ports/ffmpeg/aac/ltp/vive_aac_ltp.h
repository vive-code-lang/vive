/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_LTP_H
#define VIVE_AAC_LTP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_ltp_read(const uint8_t *src, size_t bytes, uint64_t start, uint64_t cap, uint64_t max_sfb,
                       uint64_t number, uint8_t *used, size_t used_bytes, uint64_t *cursor, uint64_t *lag, uint64_t *coefficient);
typedef bool vive_ltp_prepare_fn(const uint8_t *history, size_t history_bytes, uint8_t *time, size_t time_bytes,
                                 uint64_t lag, uint64_t coefficient, uint64_t big, uint64_t *written);
typedef bool vive_ltp_window_fn(uint8_t *time, size_t time_bytes, const uint8_t *left, size_t left_bytes,
                                const uint8_t *left_short, size_t left_short_bytes, const uint8_t *right, size_t right_bytes,
                                const uint8_t *right_short, size_t right_short_bytes, uint64_t sequence, uint64_t big,
                                uint8_t *staged, size_t stage_bytes, uint64_t *written);
typedef bool vive_ltp_mix_fn(uint8_t *spectrum, size_t bytes, const uint8_t *prediction, size_t pred_bytes,
                             const uint8_t *used, size_t used_bytes, const uint8_t *offsets, size_t offset_bytes,
                             uint64_t max_sfb, uint64_t big, uint8_t *staged, size_t stage_bytes, uint64_t *written);
typedef bool vive_ltp_update_fn(const uint8_t *saved, size_t saved_bytes, const uint8_t *mdct, size_t mdct_bytes,
                                const uint8_t *long_win, size_t long_bytes, const uint8_t *short_win, size_t short_bytes,
                                const uint8_t *output, size_t output_bytes, uint64_t sequence, uint8_t *history, size_t hist_bytes,
                                uint8_t *coeffs, size_t coef_bytes, uint8_t *staged, size_t stage_bytes, uint64_t big, uint64_t *written);
extern vive_ltp_prepare_fn vive_aac_ltp_prepare, vive_aac_ltp_prepare_fixed;
extern vive_ltp_window_fn vive_aac_ltp_window, vive_aac_ltp_window_fixed;
extern vive_ltp_mix_fn vive_aac_ltp_mix, vive_aac_ltp_mix_fixed;
extern vive_ltp_update_fn vive_aac_ltp_update, vive_aac_ltp_update_fixed;
#endif
