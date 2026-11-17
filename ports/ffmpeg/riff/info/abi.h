/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_RIFF_INFO_ABI_H
#define VIVE_FFMPEG_RIFF_INFO_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_riff_info_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_riff_chunk_begin(uint64_t, uint64_t, uint64_t *);
bool vive_riff_chunk_end(uint64_t, uint64_t);
bool vive_riff_info_tag(uint64_t, uint64_t, uint64_t);
bool vive_riff_info_write(uint64_t, uint64_t, uint64_t);

bool ff_vive_rifi_position(uint64_t, uint64_t *);
bool ff_vive_rifi_u32(uint64_t, uint64_t *);
bool ff_vive_rifi_end(uint64_t, uint64_t *);
bool ff_vive_rifi_exhausted(uint64_t, uint64_t *);
bool ff_vive_rifi_seek_relative(uint64_t, uint64_t);
bool ff_vive_rifi_skip(uint64_t, uint64_t);
bool ff_vive_rifi_log(uint64_t, uint64_t);
bool ff_vive_rifi_alloc(uint64_t, uint64_t *);
bool ff_vive_rifi_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rifi_set(uint64_t, uint64_t, uint64_t);

bool ff_vive_rifo_tell(uint64_t, uint64_t *);
bool ff_vive_rifo_seek(uint64_t, uint64_t);
bool ff_vive_rifo_u32(uint64_t, uint64_t);
bool ff_vive_rifo_u8(uint64_t, uint64_t);
bool ff_vive_rifo_even(uint64_t);
bool ff_vive_rifo_fourcc(uint64_t, uint64_t *);
bool ff_vive_rifo_length(uint64_t, uint64_t *);
bool ff_vive_rifo_put_string(uint64_t, uint64_t);
bool ff_vive_rifo_convert(uint64_t);
bool ff_vive_rifo_find(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rifo_current_io(uint64_t, uint64_t *);
#endif
