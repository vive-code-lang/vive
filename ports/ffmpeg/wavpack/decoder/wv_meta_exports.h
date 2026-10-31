/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_META_EXPORTS_H
#define VIVE_WV_META_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_wv_integer_fields(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_float_fields(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_dsd_fields(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_metadata_finish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
