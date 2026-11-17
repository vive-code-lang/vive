/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PNG_DECODER_H
#define VIVE_PNG_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_png_registered_palette(const uint8_t *,size_t,uint8_t *,size_t,uint64_t);
bool vive_png_registered_trns(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,
                              uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_png_registered_unpack(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_png_registered_palette_rgba(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,
                                      uint64_t,uint64_t,uint64_t);
bool vive_png_registered_transparency(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,
                                      uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_png_registered_delta(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                               uint64_t,uint64_t,uint64_t);
bool vive_png_registered_layer(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                               uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                               uint64_t,uint64_t);
bool vive_png_registered_clear_rect(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,
                                    uint64_t,uint64_t,uint64_t);
bool vive_png_decoder_writable(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                               uint64_t,uint64_t *,uint64_t *);
bool vive_png_decoder_readable(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                               uint64_t,uint64_t);
bool vive_png_unfilter(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_png_unfilter_inplace(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_png_registered_adam_scatter(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t);
bool vive_png_registered_deloco(uint8_t *,size_t,uint64_t,uint64_t,uint64_t);
bool vive_png_registered_latin_text(const uint8_t *,size_t,uint8_t *,size_t,uint64_t);
bool vive_png_registered_exif_hex(const uint8_t *,size_t,uint8_t *,size_t,uint64_t);
#endif
