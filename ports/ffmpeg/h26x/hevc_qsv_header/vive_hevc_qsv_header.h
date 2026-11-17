/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_QSV_HEADER_H
#define VIVE_HEVC_QSV_HEADER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_qsv_reserve_rbsp(uint64_t, uint64_t, uint64_t *);
bool ff_vive_qsv_extract_rbsp(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_qsv_release_rbsp(uint64_t);
bool ff_vive_qsv_sps_cursor(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_qsv_parse_sps(uint64_t, uint64_t *);
bool ff_vive_qsv_sps_layers(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_qsv_vps_layers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_qsv_copy_ptl(uint64_t);
bool ff_vive_qsv_sps_layer(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_qsv_vps_layer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_qsv_sps_time(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_qsv_vps_time(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_qsv_write_vps(uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_hevc_qsv_header(uint64_t job, uint64_t extradata_size, uint8_t *rbsp, size_t rbsp_capacity,
                          uint8_t *nal, size_t nal_capacity, uint64_t *outcome, uint64_t *detail);
bool vive_hevc_qsv_prepend(const uint8_t *prefix, size_t prefix_size, const uint8_t *original,
                           size_t original_size, uint8_t *destination, size_t capacity);
#endif
