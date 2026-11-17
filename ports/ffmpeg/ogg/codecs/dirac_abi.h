/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_DIRAC_H
#define VIVE_OGG_DIRAC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_dirac_header(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_dirac_timebase(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_dirac_granule(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_dirac_old_header(const uint8_t *, size_t, const uint8_t *, size_t,
                               uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_dirac_old_granule(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
#endif
