/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_EXTERNAL_RTMP_H
#define FFMPEG_VIVE_EXTERNAL_RTMP_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
bool ff_vive_librtmp_buffer(uint64_t, uint64_t *);
bool ff_vive_librtmp_connect(uint64_t, uint64_t *);
bool ff_vive_librtmp_connect_stream(uint64_t, uint64_t *);
bool ff_vive_librtmp_enable_write(uint64_t);
bool ff_vive_librtmp_finish(uint64_t, uint64_t);
bool ff_vive_librtmp_full(uint64_t, uint64_t *);
bool ff_vive_librtmp_pause(uint64_t, uint64_t, uint64_t *);
bool ff_vive_librtmp_put(uint64_t, const uint8_t *, size_t);
bool ff_vive_librtmp_ready(uint64_t);
bool ff_vive_librtmp_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_librtmp_setup(uint64_t, uint64_t *);
bool ff_vive_librtmp_time(uint64_t, uint64_t, uint64_t *);
bool ff_vive_librtmp_val(uint64_t, uint64_t);
bool vive_librtmp_log_level(uint64_t, uint64_t, uint64_t *);
bool vive_librtmp_open(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_librtmp_pause(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_librtmp_result(uint64_t, uint64_t, uint64_t *);
bool vive_librtmp_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
