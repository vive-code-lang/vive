/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_SKIP_H
#define VIVE_FFMPEG_AVC_SKIP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "writeback_api.h"

bool vive_avc_decode_skip(uint8_t *counts, size_t count, uint64_t job, uint64_t field,
                          uint64_t b_slice, uint64_t spatial, uint64_t *kind);
bool ff_vive_avcs_neighbours(uint64_t job, uint64_t kind);
bool ff_vive_avcs_caches(uint64_t job, uint64_t kind);
bool ff_vive_avcs_direct(uint64_t job, uint64_t kind, uint64_t *result);
bool ff_vive_avcs_predict(uint64_t job);
bool ff_vive_avcs_writeback(uint64_t job, uint64_t kind);
#endif
