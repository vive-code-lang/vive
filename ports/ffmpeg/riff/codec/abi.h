/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RIFF_CODEC_ABI_H
#define VIVE_RIFF_CODEC_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_rb_read16(uint64_t, uint64_t *);
bool ff_vive_rb_read32(uint64_t, uint64_t *);
bool ff_vive_rb_set_size(uint64_t, uint64_t);
bool ff_vive_rb_set_width(uint64_t, uint64_t);
bool ff_vive_rb_set_height(uint64_t, uint64_t);
bool ff_vive_rb_set_depth(uint64_t, uint64_t);
bool ff_vive_rb_put8(uint64_t, uint64_t);
bool ff_vive_rb_put16(uint64_t, uint64_t);
bool ff_vive_rb_put32(uint64_t, uint64_t);
bool ff_vive_rb_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rb_depth(uint64_t, uint64_t *);
bool ff_vive_rb_extra_size(uint64_t, uint64_t *);
bool ff_vive_rb_emit_extra(uint64_t, uint64_t);
bool vive_riff_bitmap_read(uint64_t, uint64_t, uint64_t *);
bool vive_riff_bitmap_write(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rg_reader_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rg_reader_words(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rg_writer_row(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rg_emit(uint64_t, const uint8_t *, size_t);
bool vive_riff_guid_read_result(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_riff_guid_write(uint64_t, const uint8_t *, size_t);
bool vive_riff_guid_codec(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_riff_guid_find(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rt_audio_duration(uint64_t, uint64_t *);
bool ff_vive_rt_frame_size(uint64_t, uint64_t *);
bool ff_vive_rt_audio(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rt_media_type(uint64_t, uint64_t *);
bool ff_vive_rt_time_base(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rt_slot_get(uint64_t, uint64_t *);
bool ff_vive_rt_slot_set(uint64_t, uint64_t);
bool vive_riff_timing_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
