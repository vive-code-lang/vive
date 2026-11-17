/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_STEREO3D_H
#define VIVE_AVUTIL_STEREO3D_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_stereo_name(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_stereo_from_name(const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint64_t *);
bool vive_stereo_defaults(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#endif
