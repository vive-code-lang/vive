/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_SCAN_EXPORTS_H
#define VIVE_WV_SCAN_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_wv_scan_fields(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wv_field_log(uint64_t handle, uint64_t event, uint64_t arg, uint64_t other);
bool ff_vive_wv_int_state(uint64_t handle, uint64_t bits, uint64_t shift, uint64_t mask_and, uint64_t mask_or);
bool ff_vive_wv_float_state(uint64_t handle, uint64_t flags, uint64_t shift, uint64_t exponent);
bool ff_vive_wv_term_count(uint64_t handle, uint64_t terms);
bool ff_vive_wv_primary_plane(uint64_t handle, uint64_t at, uint64_t size, uint64_t capacity, uint64_t *code);
bool ff_vive_wv_correction_plane(uint64_t handle, uint64_t at, uint64_t size, uint64_t *code);
bool ff_vive_wv_install_correction(uint64_t handle, uint64_t capacity, uint64_t crc);
bool ff_vive_wv_dsd_plane(uint64_t handle, uint64_t at, uint64_t size);
bool ff_vive_wv_extra_state(uint64_t handle, uint64_t has);
#endif
