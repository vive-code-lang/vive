/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DNXHD_H
#define VIVE_DNXHD_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_dnxhd_hr_prefix(uint64_t);
bool vive_dnxhd_prefix(uint64_t);
bool vive_dnxhd_scale_weights(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_dnxhd_probe(const uint8_t *, size_t);
bool vive_dnxhd_write_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif

#endif
