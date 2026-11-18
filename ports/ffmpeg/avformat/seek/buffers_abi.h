/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SEEK_BUFFERS_ABI_H
#define VIVE_FFMPEG_SEEK_BUFFERS_ABI_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_seek_index_clocks(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_seek_index_buffers(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_seek_stream(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_seek_base(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_seek_set_dts(uint64_t, uint64_t);
bool ff_vive_seek_buffer_entry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_seek_sizes(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_seek_resize(uint64_t, uint64_t, uint64_t *);
bool ff_vive_seek_threshold(uint64_t, uint64_t);
bool ff_vive_seek_buffer_log(uint64_t, uint64_t, uint64_t);
#endif
