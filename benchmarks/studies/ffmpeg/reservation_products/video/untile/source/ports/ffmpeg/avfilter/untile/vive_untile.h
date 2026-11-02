/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_UNTILE_H
#define VIVE_FFMPEG_UNTILE_H
#include <stdbool.h>
#include <stdint.h>
bool vive_untile_grid(uint64_t, uint64_t, uint64_t *);
bool vive_untile_dimensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_untile_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_untile_emit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_untile_acquire(uint64_t, uint64_t, uint64_t *);
bool ff_vive_untile_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_untile_release(uint64_t);
bool ff_vive_untile_submit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
