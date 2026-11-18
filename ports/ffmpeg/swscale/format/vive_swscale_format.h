/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_FORMAT_H
#define VIVE_SWSCALE_FORMAT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_fmt_pixel_type(uint64_t depth, uint64_t floating, uint64_t *type);
bool vive_sws_fmt_pixels(const uint8_t *descriptor, size_t bytes, uint64_t format,
                         uint64_t components, uint64_t flags, uint64_t chroma, uint64_t planes,
                         uint64_t encode,
                         uint64_t *layout, uint64_t *swizzle, uint64_t *pack,
                         uint64_t *shift, uint64_t *clear, uint64_t *flags0,
                         uint64_t *ranges, uint64_t *program, uint64_t *pixel,
                         uint64_t *raw);
bool vive_sws_fmt_colors(uint64_t encode, uint64_t space, uint64_t range, uint64_t flags,
                         uint64_t components, uint64_t depths, uint64_t src_components,
                         uint64_t transfer, uint64_t dither, uint64_t accurate,
                         uint64_t *program, uint64_t *noise_size, uint64_t *offsets, uint64_t *bounds);
bool vive_sws_fmt_range(uint8_t *matrix, size_t bytes, uint64_t big, uint64_t encode,
                        uint64_t format, uint64_t space, uint64_t range, uint64_t flags,
                        uint64_t components, uint64_t depths);
bool vive_sws_fmt_matrix(uint8_t *matrix, size_t bytes, uint64_t big, uint64_t encode,
                         uint64_t space, uint64_t kr, uint64_t kg, uint64_t kb);
bool vive_sws_fmt_bayer(uint8_t *matrix, size_t bytes, uint64_t size_log2, uint64_t big);
bool vive_sws_fmt_capability(uint64_t category, uint64_t value, uint64_t feature, uint64_t *supported);
bool vive_sws_fmt_admit(uint64_t width, uint64_t height, uint64_t format, uint64_t output,
                        uint64_t csp, uint64_t prim, uint64_t trc, uint64_t hardware, uint64_t range,
                        uint64_t loc, uint64_t has_eotf, uint64_t vulkan, uint64_t *supported);
bool vive_sws_fmt_frame(uint64_t fmt, uint64_t families, uint64_t count, uint64_t chroma,
                        uint64_t interlaced, uint64_t field, uint64_t rows, uint64_t colorspace,
                        uint64_t levels, uint64_t location, uint64_t primary, uint64_t transfer,
                        uint64_t *height, uint64_t *csp, uint64_t *range, uint64_t *loc,
                        uint64_t *prim, uint64_t *trc, uint64_t *max_nits, uint64_t *absolute_black);
bool vive_sws_fmt_infer(uint64_t prim, uint64_t trc, uint64_t ref_prim, uint64_t ref_trc,
                        uint64_t *gamut, uint64_t *luma);
bool vive_sws_fmt_hdr(const uint8_t *distribution, size_t bytes, uint64_t big, uint64_t windows,
                      uint64_t version, uint64_t count, uint64_t stride, uint64_t offset,
                      uint64_t has_luma, uint64_t kr, uint64_t kg, uint64_t kb, uint64_t r,
                      uint64_t g, uint64_t b, uint64_t avg, uint64_t *peak, uint64_t *mean);
bool vive_sws_fmt_equal(const uint8_t *first, size_t first_bytes, const uint8_t *second,
                        size_t second_bytes, uint64_t big, uint64_t *equal);
bool vive_sws_fmt_visit(uint64_t state, uint64_t *yes);
bool ff_vive_sws_fmt_probe_field(uint64_t state, uint64_t field, uint64_t *accepted, uint64_t *more);
#endif
