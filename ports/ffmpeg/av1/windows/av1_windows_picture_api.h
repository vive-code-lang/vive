/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_WINDOWS_PICTURE_API_H
#define VIVE_AV1_WINDOWS_PICTURE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_av1_dx_picture(uint64_t, const uint8_t *, size_t, uint8_t *, size_t);
bool ff_vive_av1_dx_field(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_dx_ref(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_av1_dx_surface(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
