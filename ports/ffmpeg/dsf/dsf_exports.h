/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DSF_EXPORTS_H
#define VIVE_DSF_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_dsf_header(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_dsf_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result);
bool vive_dsf_probe(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result);

bool ff_vive_dsf_align(uint64_t, uint64_t);
bool ff_vive_dsf_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dsf_audio(uint64_t);
bool ff_vive_dsf_audio_bytes(uint64_t, uint64_t);
bool ff_vive_dsf_bitrate(uint64_t, uint64_t);
bool ff_vive_dsf_channels(uint64_t, uint64_t);
bool ff_vive_dsf_chapters(uint64_t);
bool ff_vive_dsf_clock(uint64_t, uint64_t);
bool ff_vive_dsf_codec(uint64_t, uint64_t);
bool ff_vive_dsf_data(uint64_t, uint64_t, uint64_t);
bool ff_vive_dsf_end(uint64_t, uint64_t);
bool ff_vive_dsf_layout(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dsf_message(uint64_t, uint64_t, uint64_t);
bool ff_vive_dsf_new_stream(uint64_t, uint64_t *);
bool ff_vive_dsf_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dsf_pictures(uint64_t);
bool ff_vive_dsf_rate(uint64_t, uint64_t);
bool ff_vive_dsf_read_channel(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_dsf_release_tags(uint64_t);
bool ff_vive_dsf_scalar(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dsf_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dsf_skip(uint64_t, uint64_t);
bool ff_vive_dsf_stamp(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_dsf_tags(uint64_t, uint64_t *);
bool ff_vive_dsf_seek_metadata(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dsf_can_seek(uint64_t, uint64_t *);
bool ff_vive_dsf_channel_count(uint64_t, uint64_t *);
bool ff_vive_dsf_sample_rate(uint64_t, uint64_t *);
bool ff_vive_dsf_block_align(uint64_t, uint64_t *);
bool ff_vive_dsf_data_offset(uint64_t, uint64_t *);
bool ff_vive_dsf_data_end(uint64_t, uint64_t *);
bool ff_vive_dsf_tell(uint64_t, uint64_t *);
#endif
