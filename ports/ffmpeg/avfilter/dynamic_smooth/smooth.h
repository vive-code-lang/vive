/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DYNAMIC_SMOOTH_H
#define VIVE_FFMPEG_DYNAMIC_SMOOTH_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dynamic_smooth_frame(uint64_t link, uint64_t input, uint64_t writable,
                               uint64_t channels, uint64_t basefreq, uint64_t rate,
                               uint64_t sensitivity, uint64_t disabled, uint64_t oom,
                               uint64_t *status);
bool vive_dynamic_smooth_row(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                             uint8_t *history, size_t history_len, uint64_t wc,
                             uint64_t sensitivity, uint64_t disabled, uint64_t big);

bool vds_allocate(uint64_t link, uint64_t input, uint64_t *raw);
bool vds_plane(uint64_t link, uint64_t input, uint64_t output, uint64_t channel,
               uint64_t wc, uint64_t sensitivity, uint64_t disabled);
bool vds_free(uint64_t raw);
bool vds_send(uint64_t link, uint64_t raw, uint64_t *status);
#endif
