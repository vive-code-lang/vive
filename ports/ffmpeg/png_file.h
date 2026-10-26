/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_PNG_FILE_H
#define VIVE_PNG_FILE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_png_file_header(const uint8_t *src, size_t len, uint64_t *width, uint64_t *height);

/* On success, publish a tightly packed RGBA8 frame. On failure both outputs are untouched. */
bool vive_png_file_decode(const uint8_t *src, size_t len, uint8_t *rgba, size_t cap,
                          uint64_t *written);

/* Match FFmpeg 8.1.1 grayscale transparency on 1-, 2- and 4-bit PNGs. */
bool vive_png_file_decode_ffmpeg(const uint8_t *src, size_t len, uint8_t *rgba, size_t cap,
                                 uint64_t *written);

/* The palette and transparency offsets identify payloads in src, or zero if absent.
 * The final IDAT offset is its start in the collected stream. */
bool vive_png_file_plan(const uint8_t *src, size_t len, uint64_t *width, uint64_t *height,
                        uint64_t *layout, uint64_t *interlace, uint64_t *palette, uint64_t *transparency,
                        uint64_t *compressed_size, uint64_t *filtered_size,
                        uint64_t *row_size, uint64_t *last_idat_offset);
bool vive_png_file_collect(const uint8_t *src, size_t len, uint8_t *compressed,
                           size_t compressed_size, uint64_t *written);
bool vive_png_file_render(const uint8_t *src, size_t len, const uint8_t *filtered, size_t filtered_size,
                          uint8_t *row, size_t row_size,
                          uint8_t *rgba, size_t pixel_bytes, uint64_t width, uint64_t height,
                          uint64_t layout, uint64_t interlace, uint64_t palette,
                          uint64_t transparency, uint64_t ffmpeg, uint64_t *written);

#endif
