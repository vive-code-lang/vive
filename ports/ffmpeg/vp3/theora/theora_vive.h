/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_THEORA_H
#define VIVE_THEORA_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool ff_theora_start(uint64_t ctx, uint64_t version);
bool ff_theora_zero(uint64_t ctx);
bool ff_theora_flip(uint64_t ctx);
bool ff_theora_coded(uint64_t ctx, uint64_t width, uint64_t height);
bool ff_theora_image_size(uint64_t ctx, uint64_t width, uint64_t height, uint64_t *status);
bool ff_theora_bad_geometry(uint64_t ctx, uint64_t width, uint64_t height, uint64_t x, uint64_t y,
                            uint64_t coded_w, uint64_t coded_h);
bool ff_theora_bad_rate(uint64_t ctx);
bool ff_theora_frame_rate(uint64_t ctx, uint64_t num, uint64_t den);
bool ff_theora_aspect(uint64_t ctx, uint64_t num, uint64_t den);
bool ff_theora_pixel_format(uint64_t ctx, uint64_t format);
bool ff_theora_bad_format(uint64_t ctx);
bool ff_theora_dimensions(uint64_t ctx, uint64_t width, uint64_t height, uint64_t *status);
bool ff_theora_crop(uint64_t ctx, uint64_t width, uint64_t height, uint64_t x, uint64_t y);
bool ff_theora_color(uint64_t ctx, uint64_t system);
bool ff_theora_header_ready(uint64_t ctx);
bool ff_theora_setup_error(uint64_t ctx, uint64_t reason, uint64_t detail);
bool ff_theora_tables_ready(uint64_t ctx);
bool ff_theora_open_reset(uint64_t job);
bool ff_theora_split(uint64_t job, uint64_t expected, uint64_t *status);
bool ff_theora_part_size(uint64_t job, uint64_t index, uint64_t *size);
bool ff_theora_part(uint64_t job, uint64_t index, uint64_t skip, uint64_t *tag, uint64_t *status);
bool ff_theora_parse_part(uint64_t job, uint64_t setup, uint64_t *status);
bool ff_theora_remaining(uint64_t job, uint64_t *bits);
bool ff_theora_version(uint64_t job, uint64_t *version);
bool ff_theora_open_decoder(uint64_t job, uint64_t *status);
bool ff_theora_open_error(uint64_t job, uint64_t reason, uint64_t detail, uint64_t packet);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_theora_identification(uint64_t ctx, const uint8_t *data, size_t data_bytes, uint64_t origin,
                                uint64_t limit, uint64_t ignore_crop, uint64_t invalid, uint64_t unsupported,
                                uint64_t *out_status, uint64_t *out_next);
bool vive_theora_setup(uint64_t ctx, const uint8_t *data, size_t data_bytes, uint64_t origin, uint64_t limit,
                       uint64_t version, uint64_t admitted, uint8_t *filters, size_t filters_bytes, uint8_t *ac,
                       size_t ac_bytes, uint8_t *dc, size_t dc_bytes, uint8_t *base, size_t base_bytes,
                       uint8_t *counts, size_t counts_bytes, uint8_t *sizes, size_t sizes_bytes, uint8_t *bases,
                       size_t bases_bytes, uint8_t *trees, size_t trees_bytes, uint64_t tree_stride,
                       uint64_t count_at, uint64_t big, uint64_t invalid, uint64_t *out_status,
                       uint64_t *out_next);
bool vive_theora_open(uint64_t job, uint64_t extra_size, uint64_t *out_status);
#endif
#endif
