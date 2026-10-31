/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_BMP_H
#define VIVE_FFMPEG_BMP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_bmp_parse_frame(const uint8_t *, size_t, uint64_t index, uint64_t state,
                          uint64_t phase, uint64_t size, uint64_t left,
                          uint64_t *saved_state, uint64_t *before_join, uint64_t *after_join,
                          uint64_t *file_size, uint64_t *remaining, uint64_t *boundary);
bool vive_bmp_encode_depth(uint64_t fmt, uint64_t *bits);
bool vive_bmp_encode_layout(uint64_t fmt, uint64_t width, uint64_t height,
                            uint64_t *row, uint64_t *stride, uint64_t *header, uint64_t *total);
bool vive_bmp_encode_header(uint8_t *, size_t, uint64_t fmt, uint64_t width, uint64_t height,
                            uint64_t header, uint64_t total);
bool vive_bmp_encode_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t fmt, uint64_t big);
bool vive_bmp_encode_rows(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t first, uint64_t pitch, uint64_t suffix_at, uint64_t row,
                          uint64_t stride, uint64_t height, uint64_t big16);
bool vive_bmp_decode_header(const uint8_t *, size_t, uint64_t logical, uint64_t *declared,
                            uint64_t *effective, uint64_t *offset, uint64_t *info, uint64_t *width, uint64_t *height,
                            uint64_t *depth, uint64_t *comp, uint64_t *red, uint64_t *green, uint64_t *blue,
                            uint64_t *alpha, uint64_t *status);
bool vive_bmp_decode_format(uint64_t depth, uint64_t comp, uint64_t offset, uint64_t info,
                            uint64_t red, uint64_t green, uint64_t blue, uint64_t alpha,
                            uint64_t *format, uint64_t *status);
bool vive_bmp_decode_layout(uint64_t width, uint64_t height, uint64_t depth, uint64_t comp,
                            uint64_t bytes, uint64_t *stride, uint64_t *missing);
bool vive_bmp_decode_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t info, uint64_t offset,
                             uint64_t depth, uint64_t big, uint64_t *result);
bool vive_bmp_decode_rows(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t first,
                          uint64_t pitch, uint64_t suffix_at, uint64_t width, uint64_t height,
                          uint64_t signed_height, uint64_t depth, uint64_t stride, uint64_t big);
bool vive_bmp_decode_rle(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t first, uint64_t pitch, uint64_t suffix_at, uint64_t width,
                         uint64_t height, uint64_t signed_height, uint64_t comp, uint64_t depth,
                         uint64_t big, uint64_t *diag, uint64_t *consumed, uint64_t *column, uint64_t *line, uint64_t *run,
                         uint64_t *published_first, uint64_t *published_pitch);
bool vive_bmp_alpha_present(const uint8_t *, size_t, uint64_t first, uint64_t pitch, uint64_t width,
                            uint64_t height, uint64_t *found);
bool vive_bmp_blank_rows(uint8_t *, size_t, uint8_t *, size_t, uint64_t first, uint64_t pitch,
                         uint64_t suffix_at, uint64_t height);
#endif
#endif
