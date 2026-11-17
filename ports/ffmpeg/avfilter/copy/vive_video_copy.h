/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VIDEO_COPY_H
#define VIVE_VIDEO_COPY_H
#include <stdbool.h>
#include <stdint.h>

bool vive_video_copy_span(uint64_t offset, uint64_t capacity, uint64_t bytes, uint64_t rows, uint64_t stride, uint64_t *valid);
bool vive_video_copy_query(uint64_t job, uint64_t hardware, uint64_t *status);
bool vive_video_copy_frame(uint64_t job, uint64_t raw, uint64_t w, uint64_t h, uint64_t nomem, uint64_t invalid, uint64_t *status);

bool ff_vive_vcopy_formats(uint64_t job, uint64_t required, uint64_t rejected, uint64_t *code);
bool ff_vive_vcopy_alloc(uint64_t job, uint64_t w, uint64_t h, uint64_t *raw);
bool ff_vive_vcopy_props(uint64_t dst, uint64_t src, uint64_t *code);
bool ff_vive_vcopy_layout(uint64_t job, uint64_t src);
bool ff_vive_vcopy_view(uint64_t job, uint64_t raw, uint64_t index, uint64_t *offset, uint64_t *capacity,
                        uint64_t *bytes, uint64_t *rows, uint64_t *stride);
bool ff_vive_vcopy_candidate(uint64_t raw, uint64_t index, uint64_t slot, uint64_t *offset, uint64_t *capacity);
bool ff_vive_vcopy_pixels(uint64_t dst, uint64_t src, uint64_t *code);
bool ff_vive_vcopy_free(uint64_t raw);
bool ff_vive_vcopy_send(uint64_t job, uint64_t raw, uint64_t *code);
#endif
