/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JFIF_H
#define VIVE_JFIF_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jfif_fetch(uint64_t job, uint64_t *raw, uint64_t *error);
bool ff_vive_jfif_shape(uint64_t job, uint64_t *skip, uint64_t *size, uint64_t *reason);
bool ff_vive_jfif_reserve(uint64_t job, uint64_t size, uint64_t *raw, uint64_t *error);
bool ff_vive_jfif_write(uint64_t job, uint64_t skip);
bool ff_vive_jfif_props(uint64_t job, uint64_t *error);
bool ff_vive_jfif_free(uint64_t raw);
bool ff_vive_jfif_unref(uint64_t raw);
bool ff_vive_jfif_log(uint64_t job, uint64_t reason);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jfif_filter(uint64_t job, uint64_t *status);
bool vive_jfif_shape(const uint8_t *src, size_t n, uint64_t *skip, uint64_t *size, uint64_t *reason);
bool vive_jfif_header(uint8_t *dst, size_t cap,
                     const uint8_t *dc_y, size_t ndcy, const uint8_t *dc_c, size_t ndcc,
                     const uint8_t *dc_codes, size_t ndc, const uint8_t *ac_y, size_t nacy,
                     const uint8_t *ac_y_codes, size_t ny, const uint8_t *ac_c, size_t nacc,
                     const uint8_t *ac_c_codes, size_t nc);
bool vive_jfif_write(const uint8_t *src, size_t n, const uint8_t *header, size_t nh,
                     uint8_t *dst, size_t cap, uint64_t skip);
#endif
#endif
