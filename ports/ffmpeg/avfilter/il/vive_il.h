/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IL_H
#define VIVE_IL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_il_reject_formats(uint64_t palette, uint64_t hardware, uint64_t *flags);
bool vive_il_chroma_height(uint64_t height, uint64_t shift, uint64_t *chroma);
bool vive_il_frame(uint64_t job, uint64_t frame, uint64_t planes, uint64_t alpha,
                   uint64_t height, uint64_t chroma, uint64_t nomem, uint64_t invalid,
                   uint64_t *status);
bool vive_il_copy_bytes(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size);
bool vive_il_clear_bytes(uint8_t *dst, size_t size);
bool vive_il_rows_within(uint64_t offset, uint64_t capacity, uint64_t width,
                         uint64_t rows, uint64_t stride, uint64_t *valid);

bool ff_vive_il_allocate(uint64_t job, uint64_t *frame);
bool ff_vive_il_properties(uint64_t dst, uint64_t src, uint64_t *status);
bool ff_vive_il_project(uint64_t job, uint64_t index, uint64_t height, uint64_t kind);
bool ff_vive_il_view(uint64_t job, uint64_t output, uint64_t plane, uint64_t *base,
                     uint64_t *width, uint64_t *height, uint64_t *pitch);
bool ff_vive_il_plan(uint64_t job, uint64_t plane, uint64_t *height, uint64_t *mode, uint64_t *swap);
bool ff_vive_il_copy_row(uint64_t job, uint64_t plane, uint64_t from, uint64_t to);
bool ff_vive_il_clear_row(uint64_t job, uint64_t plane, uint64_t to);
bool ff_vive_il_free(uint64_t frame);
bool ff_vive_il_send(uint64_t job, uint64_t frame, uint64_t *status);
#endif
