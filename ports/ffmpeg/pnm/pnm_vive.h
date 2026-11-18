/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PNM_H
#define VIVE_FFMPEG_PNM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_netpbm_header(const uint8_t *, size_t, uint64_t yuv, uint64_t long_max, uint64_t *ok, uint64_t *used,
                        uint64_t *magic, uint64_t *width, uint64_t *coded_height, uint64_t *height,
                        uint64_t *format, uint64_t *limit, uint64_t *scale_at, uint64_t *scale_size,
                        uint64_t *invalid_limit);
bool vive_netpbm_parse_remaining(uint64_t remaining, uint64_t size, uint64_t *left, uint64_t *next);
bool vive_netpbm_parse_boundary(const uint8_t *, size_t, uint64_t at, uint64_t magic, uint64_t half,
                                uint64_t image_size, uint64_t skip, uint64_t buffered, uint64_t already,
                                uint64_t size, uint64_t *next, uint64_t *left, uint64_t *resume);
bool vive_netpbm_row(uint64_t magic, uint64_t width, uint64_t height, uint64_t channels, uint64_t bits,
                     uint64_t yuv, uint64_t writing, uint64_t ordinal, uint64_t *plane, uint64_t *line,
                     uint64_t *pixels, uint64_t *planes, uint64_t *frame_bytes, uint64_t *wire_bytes);
bool vive_netpbm_image(uint64_t magic, uint64_t width, uint64_t height, uint64_t channels, uint64_t bits,
                       uint64_t yuv, uint64_t *rows, uint64_t *minimum);
bool vive_netpbm_plane(uint64_t magic, uint64_t width, uint64_t height, uint64_t channels, uint64_t bits,
                       uint64_t yuv, uint64_t index, uint64_t *row_bytes, uint64_t *rows, uint64_t *flip);
bool vive_netpbm_readable(uint64_t address, uint64_t base, uint64_t capacity, uint64_t borrowed,
                          uint64_t pitch, uint64_t width, uint64_t rows, uint64_t packet, uint64_t length);
bool vive_netpbm_writable(uint64_t extent, uint64_t offset, uint64_t pitch, uint64_t width, uint64_t rows,
                          uint64_t base, uint64_t packet, uint64_t readable, uint64_t *low, uint64_t *step);
bool vive_netpbm_disjoint(uint64_t left, uint64_t lwidth, uint64_t lrows, uint64_t lpitch, uint64_t right,
                          uint64_t rwidth, uint64_t rrows, uint64_t rpitch);
bool vive_netpbm_put_header(uint8_t *, size_t, const uint8_t *scale, size_t scale_length, uint64_t magic,
                            uint64_t width, uint64_t height, uint64_t channels, uint64_t bits,
                            uint64_t yuv, uint64_t *written);
bool vive_netpbm_encode_row(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t magic, uint64_t width, uint64_t bits,
                            uint64_t rounding_mode, uint64_t big, uint64_t *exceptions);
bool vive_netpbm_decode_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t magic, uint64_t width, uint64_t channels, uint64_t bits, uint64_t limit,
                            uint64_t yuv, uint64_t little, uint64_t scale, uint64_t native_half, uint64_t big, uint64_t *consumed);
#endif
#endif
