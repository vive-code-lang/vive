/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MJPEG_DCT_ENCODE_H
#define VIVE_MJPEG_DCT_ENCODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jdct_bit_count(uint64_t job, uint64_t *count);
bool ff_vive_jdct_block(uint64_t job, uint64_t index, uint64_t channel, uint64_t table, uint64_t record);
bool ff_vive_jdct_check_format(uint64_t job, uint64_t *result);
bool ff_vive_jdct_clear_escape(uint64_t job, uint64_t slice);
bool ff_vive_jdct_clone(uint64_t job, uint64_t *result);
bool ff_vive_jdct_codes(uint64_t job, uint64_t table, uint64_t defaults);
bool ff_vive_jdct_costs(uint64_t job);
bool ff_vive_jdct_dc(uint64_t job, uint64_t table, uint64_t delta);
bool ff_vive_jdct_diagnose(uint64_t job, uint64_t kind, uint64_t *result);
bool ff_vive_jdct_end(uint64_t job);
bool ff_vive_jdct_entry(uint64_t job, uint64_t table, uint64_t symbol, uint64_t *length, uint64_t *code);
bool ff_vive_jdct_escape(uint64_t job);
bool ff_vive_jdct_flip(uint64_t job, uint64_t plane, uint64_t last);
bool ff_vive_jdct_forward(uint64_t job, uint64_t *result);
bool ff_vive_jdct_free(uint64_t job);
bool ff_vive_jdct_header(uint64_t job, uint64_t use_slices);
bool ff_vive_jdct_histogram(uint64_t job);
bool ff_vive_jdct_layout(uint64_t job, uint64_t *slices, uint64_t *optimal, uint64_t *macroblocks,
                         uint64_t *format);
bool ff_vive_jdct_marker(uint64_t job, uint64_t value);
bool ff_vive_jdct_mode(uint64_t job, uint64_t optimal, uint64_t capacity, uint64_t *result);
bool ff_vive_jdct_optimize(uint64_t job, uint64_t table);
bool ff_vive_jdct_put(uint64_t job, uint64_t length, uint64_t value);
bool ff_vive_jdct_release(uint64_t job);
bool ff_vive_jdct_replay(uint64_t job, uint64_t write, uint64_t *bytes);
bool ff_vive_jdct_reserve(uint64_t job, uint64_t threshold, uint64_t growth, uint64_t *result);
bool ff_vive_jdct_reset_dc(uint64_t job, uint64_t value);
bool ff_vive_jdct_save_escape(uint64_t job);
bool ff_vive_jdct_start(uint64_t job, uint64_t low, uint64_t high, uint64_t *result);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jpeg_dct_macroblock(uint64_t job, uint64_t format, uint64_t width, uint64_t mx,
                              uint64_t record);
bool vive_jpeg_dct_block(const uint8_t *block, size_t block_size, const uint8_t *scan, size_t scan_size,
                         uint8_t *dst, size_t dst_size, uint64_t job, uint64_t table, uint64_t prior,
                         uint64_t last, uint64_t record, uint64_t big, uint64_t *next_dc,
                         uint64_t *written);
bool vive_jpeg_dct_trellis(const uint8_t *sizes, size_t sizes_size, uint8_t *costs, size_t costs_size);
bool vive_jpeg_dct_histogram(const uint8_t *records, size_t records_size, uint8_t *counts,
                             size_t counts_size, uint64_t big);
bool vive_jpeg_dct_replay(const uint8_t *records, size_t records_size, uint64_t job, uint64_t write,
                          uint64_t big, uint64_t *space);
bool vive_jpeg_dct_init(uint64_t job, uint64_t width, uint64_t height, uint64_t qprd, uint64_t *result);
bool vive_jpeg_dct_close(uint64_t job);
bool vive_jpeg_dct_header(uint64_t job, uint64_t slices, uint64_t optimal);
bool vive_jpeg_dct_stuffing(uint64_t job, uint64_t optimal, uint64_t mx, uint64_t my, uint64_t rows,
                            uint64_t slices, uint64_t *result);
bool vive_jpeg_dct_amv(uint64_t job, uint64_t height, uint64_t coded_height, uint64_t strict,
                       uint64_t *result);
bool vive_jpeg_dct_ranges(uint64_t strict, uint64_t *first, uint64_t *count);
bool vive_jpeg_dct_length_histogram(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                   uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                   uint64_t, uint64_t);
bool vive_jpeg_dct_optimal(const uint8_t *counts, size_t counts_size, uint8_t *bits, size_t bits_size,
                           uint8_t *values, size_t values_size, uint8_t *rank, size_t rank_size,
                           uint8_t *stack, size_t stack_size, uint8_t *weights, size_t weights_size,
                           uint8_t *nodes, size_t nodes_size, uint8_t *depths, size_t depths_size,
                           uint64_t big);
#endif
#endif
