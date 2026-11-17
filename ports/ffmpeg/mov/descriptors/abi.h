/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MP4_DESCRIPTOR_ABI_H
#define VIVE_FFMPEG_MP4_DESCRIPTOR_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_mp4_desc_length(uint64_t, uint64_t *);
bool vive_mp4_desc_descriptor(uint64_t, uint64_t, uint64_t *);
bool vive_mp4_desc_elementary(uint64_t, uint64_t);
bool vive_mp4_desc_decoder(uint64_t, uint64_t, uint64_t *);
bool vive_mp4_desc_esds(uint64_t, uint64_t, uint64_t *);

bool ff_vive_md_uint(uint64_t, uint64_t, uint64_t *);
bool ff_vive_md_skip(uint64_t, uint64_t);
bool ff_vive_md_store(uint64_t, uint64_t);
bool ff_vive_md_trace(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_md_count(uint64_t, uint64_t *);
bool ff_vive_md_select(uint64_t, uint64_t);
bool ff_vive_md_bitrate(uint64_t, uint64_t);
bool ff_vive_md_lookup(uint64_t, uint64_t *);
bool ff_vive_md_set_codec(uint64_t, uint64_t);
bool ff_vive_md_extra(uint64_t, uint64_t, uint64_t *);
bool ff_vive_md_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_md_audio(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_md_layout(uint64_t, uint64_t);
bool ff_vive_md_mp3_rate(uint64_t, uint64_t *);
bool ff_vive_md_hz(uint64_t, uint64_t);
bool ff_vive_md_trace_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_md_audio_codec(uint64_t, uint64_t);
#endif
