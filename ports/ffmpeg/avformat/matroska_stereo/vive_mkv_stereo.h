/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MKV_STEREO_H
#define VIVE_FFMPEG_MKV_STEREO_H
#include <stdbool.h>
#include <stdint.h>
bool vive_mkv_read_stereo(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_write_stereo(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkst_metadata(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkst_match(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkst_number(uint64_t, uint64_t *);
bool ff_vive_mkst_data(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkst_emit(uint64_t, uint64_t);
bool ff_vive_mkst_error(uint64_t, uint64_t);
bool vive_mkv_bind_stereo(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkst_alloc(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkst_attach(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkst_release(uint64_t);
#endif
