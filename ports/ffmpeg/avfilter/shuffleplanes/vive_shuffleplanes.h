/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SHUFFLEPLANES_H
#define VIVE_SHUFFLEPLANES_H
#include <stdbool.h>
#include <stdint.h>

bool vive_shuffle_query(uint64_t job, uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                        uint64_t excluded, uint64_t *status);
bool vive_shuffle_config(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t planes, uint64_t *copy);
bool vive_shuffle_frame(uint64_t job, uint64_t address, uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                        uint64_t planes, uint64_t copy, uint64_t nomem, uint64_t invalid, uint64_t *status);
bool vive_shuffle_rows_within(uint64_t offset, uint64_t capacity, uint64_t width,
                              uint64_t rows, uint64_t stride, uint64_t *valid);
bool ff_vive_shuffle_desc(uint64_t fmt, uint64_t *flags, uint64_t *planes, uint64_t *x, uint64_t *y);
bool ff_vive_shuffle_append(uint64_t job, uint64_t fmt, uint64_t *status);
bool ff_vive_shuffle_formats(uint64_t job, uint64_t *status);
bool ff_vive_shuffle_geometry(uint64_t job, uint64_t *borrowed);
bool ff_vive_shuffle_extent(uint64_t job, uint64_t p, uint64_t *width, uint64_t *rows);
bool ff_vive_shuffle_original(uint64_t job, uint64_t plane);
bool ff_vive_shuffle_stage(uint64_t job, uint64_t to, uint64_t from, uint64_t copy);
bool ff_vive_shuffle_install(uint64_t job);
bool ff_vive_shuffle_alloc(uint64_t job, uint64_t *out);
bool ff_vive_shuffle_output(uint64_t job, uint64_t plane);
bool ff_vive_shuffle_span(uint64_t job, uint64_t output, uint64_t plane, uint64_t *low,
                          uint64_t *width, uint64_t *rows, uint64_t *pitch);
bool ff_vive_shuffle_pixels(uint64_t job, uint64_t *status);
bool ff_vive_shuffle_props(uint64_t job, uint64_t *status);
bool ff_vive_shuffle_free(uint64_t address);
bool ff_vive_shuffle_send(uint64_t job, uint64_t address, uint64_t *status);
#endif
