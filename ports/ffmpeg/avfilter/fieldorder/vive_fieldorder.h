/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIELDORDER_H
#define VIVE_FIELDORDER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_fieldorder_format(uint64_t flags, uint64_t excluded, uint64_t components, uint64_t chroma_h,
                            uint64_t *admitted);
bool vive_fieldorder_move(uint8_t *plane, size_t length, uint64_t origin, uint64_t stride,
                          uint64_t width, uint64_t height, uint64_t up, uint64_t *rows_done);
bool vive_fieldorder_copy(const uint8_t *source, size_t source_size, uint8_t *output, size_t output_size,
                          uint64_t source_origin, uint64_t source_stride, uint64_t output_origin,
                          uint64_t output_stride, uint64_t width, uint64_t height, uint64_t up, uint64_t *rows_done);
bool vive_fieldorder_frame(uint64_t link, uint64_t raw, uint64_t height, uint64_t flags,
                           uint64_t interlaced, uint64_t top_first, uint64_t up,
                           uint64_t nomem, uint64_t invalid, uint64_t *status);

bool ff_vive_field_writable(uint64_t raw, uint64_t *value);
bool ff_vive_field_alloc(uint64_t link, uint64_t raw, uint64_t *allocated);
bool ff_vive_field_plane(uint64_t link, uint64_t src, uint64_t dst, uint64_t index, uint64_t height,
                         uint64_t up, uint64_t *present);
bool ff_vive_field_send(uint64_t link, uint64_t raw, uint64_t flags, uint64_t *status);
bool ff_vive_field_free(uint64_t raw);
bool ff_vive_field_log(uint64_t link, uint64_t reason);
#endif
