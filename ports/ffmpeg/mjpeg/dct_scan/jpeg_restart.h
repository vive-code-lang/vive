/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_JPEG_RESTART_H
#define VIVE_FFMPEG_JPEG_RESTART_H
#include <stdbool.h>
#include <stdint.h>

bool vive_mjpeg_dct_restart_tick(uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
