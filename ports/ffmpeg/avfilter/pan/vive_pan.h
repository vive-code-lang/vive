/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PAN_H
#define VIVE_FFMPEG_PAN_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vpan_allocate(uint64_t, uint64_t *);
bool vpan_convert(uint64_t, uint64_t, uint64_t);
bool vpan_copy_layout(uint64_t, uint64_t, uint64_t *);
bool vpan_degenerate(uint64_t);
bool vpan_free_frame(uint64_t);
bool vpan_free_layout(uint64_t);
bool vpan_free_swr(uint64_t);
bool vpan_input_counts(uint64_t, uint64_t *);
bool vpan_input_index(uint64_t, uint64_t, uint64_t *);
bool vpan_layout(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vpan_limit(uint64_t);
bool vpan_log_mapping(uint64_t);
bool vpan_log_row(uint64_t, uint64_t);
bool vpan_message(uint64_t, uint64_t, uint64_t, uint64_t);
bool vpan_name(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vpan_options(uint64_t, uint64_t, uint64_t);
bool vpan_output(uint64_t, uint64_t, uint64_t *);
bool vpan_output_index(uint64_t, uint64_t, uint64_t *);
bool vpan_output_layout(uint64_t, uint64_t *);
bool vpan_output_ref(uint64_t, uint64_t *);
bool vpan_properties(uint64_t, uint64_t);
bool vpan_scan_gain(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vpan_send(uint64_t, uint64_t, uint64_t *);
bool vpan_set_mapping(uint64_t);
bool vpan_set_matrix(uint64_t);
bool vpan_swr_init(uint64_t, uint64_t *);

bool vive_pan_init(uint64_t job, uint8_t *text, size_t size, uint8_t *matrix, size_t matrix_size,
                   uint64_t present, uint64_t long_bits, uint64_t big, uint64_t invalid,
                   uint64_t limit, uint64_t *code);
bool vive_pan_pure(const uint8_t *matrix, size_t matrix_size, uint64_t rows, uint64_t big, uint64_t *pure);
bool vive_pan_config(uint64_t link, uint8_t *matrix, size_t matrix_size, uint8_t *map, size_t map_size,
                     uint64_t inputs, uint64_t outputs, uint64_t named, uint64_t normal,
                     uint64_t pure, uint64_t big, uint64_t oom, uint64_t limit, uint64_t *code);
bool vive_pan_formats(uint64_t job, uint64_t *code);
bool vive_pan_frame(uint64_t link, uint64_t input, uint64_t oom, uint64_t *code);
bool vive_pan_uninit(uint64_t ctx);
#endif
