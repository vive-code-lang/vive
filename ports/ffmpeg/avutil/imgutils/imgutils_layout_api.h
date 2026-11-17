/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IMGUTILS_LAYOUT_API_H
#define VIVE_IMGUTILS_LAYOUT_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_image_steps(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_image_linesize(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_image_linesizes(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_image_sizes(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_image_pointers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_image_alignment(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_image_check_size(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_image_sar(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_image_palette(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_image_clear_gap(uint8_t *, size_t, uint64_t);
bool vive_image_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_image_align_lines(uint64_t, uint64_t);
bool ff_vive_image_allocate_bytes(uint64_t, uint64_t *);
bool ff_vive_image_assign(uint64_t, uint64_t, uint64_t *);
bool ff_vive_image_check_dimensions(uint64_t, uint64_t *);
bool ff_vive_image_free_bytes(uint64_t);
bool ff_vive_image_measure(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_image_palette_span(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_image_read_lines(uint64_t, uint64_t, uint64_t *);
bool ff_vive_image_warn_alignment(uint64_t);
bool ff_vive_image_write_palette(uint64_t);
bool ff_vive_image_zero_padding(uint64_t, uint64_t, uint64_t);

#endif
