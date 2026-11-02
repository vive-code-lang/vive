/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SAMPLEFMT_H
#define VIVE_SAMPLEFMT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sample_info(uint64_t fmt, uint64_t *width, uint64_t *planar, uint64_t *alt);
bool vive_sample_alt(uint64_t fmt, uint64_t desired, uint64_t *result);
bool vive_sample_name_offset(uint64_t fmt, uint64_t *offset);
bool vive_sample_find(const uint8_t *names, size_t names_size, const uint8_t *input, size_t length, uint64_t *fmt);
bool vive_sample_format_text(const uint8_t *names, size_t names_size, uint8_t *dst, size_t size, uint64_t fmt, uint64_t *written);
bool vive_sample_layout(uint64_t channels, uint64_t samples, uint64_t fmt, uint64_t align,
                        uint64_t *line, uint64_t *size, uint64_t *planes);
bool vive_sample_fill(uint8_t *slots, size_t size, uint64_t base, uint64_t planes, uint64_t line, uint64_t *written);
bool vive_sample_disjoint(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len, uint64_t *written);
bool vive_sample_within(uint8_t *data, size_t len, uint64_t src, uint64_t dst, uint64_t n, uint64_t *written);
bool vive_sample_paint(uint8_t *dst, size_t len, uint64_t value, uint64_t *written);
bool vive_sample_initialize(uint8_t *dst, size_t len, uint64_t planes, uint64_t line, uint64_t active, uint64_t silence, uint64_t *written);
bool vive_sample_alloc(uint64_t slots, uint64_t lineout, uint64_t channels, uint64_t samples,
                       uint64_t fmt, uint64_t align, uint64_t *result);
bool vive_sample_alloc_array(uint64_t output, uint64_t lineout, uint64_t channels, uint64_t samples,
                             uint64_t fmt, uint64_t align, uint64_t *result);
bool vive_sample_copy(uint64_t dst, uint64_t src, uint64_t dst_offset, uint64_t src_offset,
                      uint64_t count, uint64_t channels, uint64_t fmt, uint64_t *written);
bool vive_sample_silence(uint64_t dst, uint64_t offset, uint64_t count, uint64_t channels, uint64_t fmt, uint64_t *written);

bool vive_sample_malloc(uint64_t bytes, uint64_t *ptr);
bool vive_sample_calloc(uint64_t output, uint64_t planes, uint64_t *ptr);
bool vive_sample_clear(uint64_t output);
bool vive_sample_free(uint64_t ptr);
bool vive_sample_install(uint64_t slots, uint64_t lineout, uint64_t ptr, uint64_t planes, uint64_t line, uint64_t active, uint64_t silence);
bool vive_sample_copy_plane(uint64_t dst, uint64_t src, uint64_t index, uint64_t to, uint64_t from, uint64_t bytes);
bool vive_sample_fill_plane(uint64_t dst, uint64_t index, uint64_t at, uint64_t bytes, uint64_t silence);
#endif
