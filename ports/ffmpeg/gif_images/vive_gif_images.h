/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_GIF_IMAGES_H
#define VIVE_GIF_IMAGES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_gif_transform_row(const uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, uint64_t, uint8_t *, size_t);
bool vive_gif_encoder_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_gif_codec_signature(const uint8_t *, size_t);
bool vive_gif_decoder_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_gif_canvases_disjoint(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_gif_copy_canvas(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t);
bool vive_gif_prepare_canvas(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_gif_paint_row(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
#endif
