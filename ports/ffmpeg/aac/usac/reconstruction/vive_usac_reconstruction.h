/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_USAC_RECONSTRUCTION_H
#define VIVE_FFMPEG_USAC_RECONSTRUCTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_usac_recon_noise(const uint8_t *offsets, size_t offsets_bytes,
                           const uint8_t *groups, size_t groups_bytes,
                           uint8_t *coeff, size_t coeff_bytes, uint8_t *sfo, size_t sfo_bytes,
                           uint64_t n_groups, uint64_t bands, uint64_t short_frame,
                           uint64_t short_window, uint64_t level, uint64_t offset,
                           uint64_t seed, uint64_t big, uint64_t *next_seed);
bool vive_usac_recon_scale(const uint8_t *offsets, size_t offsets_bytes,
                           const uint8_t *groups, size_t groups_bytes,
                           const uint8_t *sf, size_t sf_bytes, uint8_t *coeff, size_t coeff_bytes,
                           uint64_t n_groups, uint64_t bands, uint64_t big);
bool vive_usac_recon_downmix(const uint8_t *offsets, size_t offsets_bytes,
                             const uint8_t *groups, size_t groups_bytes,
                             const uint8_t *used, size_t used_bytes,
                             const uint8_t *left, size_t left_bytes,
                             const uint8_t *right, size_t right_bytes, uint8_t *mix, size_t mix_bytes,
                             uint64_t n_groups, uint64_t bands, uint64_t previous,
                             uint64_t direction, uint64_t big);
bool vive_usac_recon_stereo(const uint8_t *offsets, size_t offsets_bytes,
                            const uint8_t *groups, size_t groups_bytes,
                            const uint8_t *used, size_t used_bytes,
                            const uint8_t *alpha_re, size_t re_bytes,
                            const uint8_t *alpha_im, size_t im_bytes,
                            const uint8_t *mix, size_t mix_bytes,
                            uint8_t *left, size_t left_bytes, uint8_t *right, size_t right_bytes,
                            uint64_t n_groups, uint64_t bands, uint64_t direction, uint64_t big);
bool vive_usac_recon_filter(uint64_t sequence, uint64_t current, uint64_t old,
                            uint64_t previous, uint64_t *row, uint64_t *shape);
bool vive_usac_recon_imag(const uint8_t *real, size_t real_bytes,
                          const uint8_t *filter, size_t filter_bytes,
                          uint8_t *imag, size_t imag_bytes, uint64_t length,
                          uint64_t negate_even, uint64_t negate_odd, uint64_t big);
bool vive_usac_recon_plan(uint8_t *ops, size_t bytes, uint64_t channels, uint64_t common,
                          uint64_t mask, uint64_t use_previous, uint64_t tns_lr, uint64_t tns, uint64_t core,
                          uint64_t short_frame, uint64_t *count);
#endif
