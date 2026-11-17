/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_WAVEFORMAT_READ_ABI_H
#define VIVE_FFMPEG_WAVEFORMAT_READ_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_waveformat_codec_id(uint64_t, uint64_t, uint64_t *);
bool vive_waveformat_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_waveformat_xma_channels(const uint8_t *, size_t, uint64_t, uint64_t *);

bool ff_vive_wr_uint(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wr_skip(uint64_t, uint64_t);
bool ff_vive_wr_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_wr_begin(uint64_t);
bool ff_vive_wr_hz(uint64_t, uint64_t);
bool ff_vive_wr_align(uint64_t, uint64_t);
bool ff_vive_wr_bits(uint64_t, uint64_t);
bool ff_vive_wr_bitrate(uint64_t, uint64_t);
bool ff_vive_wr_tag(uint64_t, uint64_t);
bool ff_vive_wr_codec(uint64_t, uint64_t);
bool ff_vive_wr_mask(uint64_t, uint64_t);
bool ff_vive_wr_layout(uint64_t, uint64_t);
bool ff_vive_wr_guid(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wr_guid_codec(uint64_t, uint64_t *);
bool ff_vive_wr_extra(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wr_xma(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wr_xma_channels(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wr_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wr_lookup(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wr_pcm(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
