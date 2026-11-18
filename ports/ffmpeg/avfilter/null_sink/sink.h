/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_NULL_SINK_H
#define VIVE_FFMPEG_NULL_SINK_H
#include <stdbool.h>
#include <stdint.h>
bool vive_null_sink_frame(uint64_t raw, uint64_t *status);
bool vnls_release(uint64_t raw);
#endif
