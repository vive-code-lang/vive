/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_EBML_H
#define VIVE_MKV_EBML_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_vint_prefix(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mkv_read_number(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_octet(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_io_status(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_vint_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vive_mkv_element_number(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *, uint64_t *);
bool vive_mkv_scalar(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *, uint64_t *);
bool vive_mkv_master(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_string(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_text_bytes(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mkv_binary(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_binary_bytes(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *);

bool ff_vive_mkv_depth_error(uint64_t, uint64_t);
bool ff_vive_mkv_level(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_strdup(uint64_t, uint64_t *);
bool ff_vive_mkv_malloc(uint64_t, uint64_t *);
bool ff_vive_mkv_free(uint64_t);
bool ff_vive_mkv_string_get(uint64_t, uint64_t *);
bool ff_vive_mkv_string_set(uint64_t, uint64_t);
bool ff_vive_mkv_text_range(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_realloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_binary_range(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_bin_set(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_bin_clear(uint64_t);
bool ff_vive_mkv_span(uint64_t, uint8_t *, size_t, uint64_t *);
#endif
