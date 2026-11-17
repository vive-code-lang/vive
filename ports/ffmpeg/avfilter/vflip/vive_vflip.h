/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VFLIP_H
#define VIVE_VFLIP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vflip_kind(uint64_t flags, uint64_t bayer_flag, uint64_t component_step, uint64_t *kind);
bool vive_vflip_view(uint64_t index, uint64_t height, uint64_t vsub, uint64_t origin, uint64_t stride,
                     uint64_t low, uint64_t high, uint64_t *flipped, uint64_t *pitch);
bool vive_vflip_bayer(const uint8_t *src, size_t source_size, uint8_t *dst, size_t output_size,
                      uint64_t origin, uint64_t stride, uint64_t out, uint64_t pitch,
                      uint64_t row_bytes, uint64_t height, uint64_t *rows_done);
bool vive_vflip_buffer(uint64_t link, uint64_t width, uint64_t height, uint64_t vsub, uint64_t *output);
bool vive_vflip_frame(uint64_t link, uint64_t raw, uint64_t input_height, uint64_t width, uint64_t height,
                      uint64_t vsub, uint64_t kind, uint64_t nomem, uint64_t invalid, uint64_t *status);

bool ff_vive_vflip_alloc(uint64_t link, uint64_t width, uint64_t height, uint64_t source, uint64_t *output);
bool ff_vive_vflip_plane(uint64_t raw, uint64_t index, uint64_t height, uint64_t vsub);
bool ff_vive_vflip_bayer(uint64_t src, uint64_t dst, uint64_t bytes, uint64_t height);
bool ff_vive_vflip_free(uint64_t raw);
bool ff_vive_vflip_send(uint64_t link, uint64_t raw, uint64_t *status);
bool ff_vive_vflip_log_odd(uint64_t link);
#endif
