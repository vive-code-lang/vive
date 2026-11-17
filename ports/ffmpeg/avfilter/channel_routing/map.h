/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CHANNELMAP_H
#define VIVE_FFMPEG_CHANNELMAP_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_channelmap_mode(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_channelmap_init(uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channelmap_config(uint64_t, uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channelmap_frame(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_channelmap_formats(uint64_t, uint64_t *);

bool vcm_channel_name(uint64_t, uint64_t, uint64_t *);
bool vcm_layout_from_mask(uint64_t, uint64_t, uint64_t *);
bool vcm_default_layout(uint64_t, uint64_t, uint64_t *);
bool vcm_index_of(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vcm_report(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vcm_allocate_planes(uint64_t, uint64_t);
bool vcm_snapshot(uint64_t);
bool vcm_extended(uint64_t, uint64_t);
bool vcm_inline(uint64_t);
bool vcm_assign(uint64_t, uint64_t, uint64_t);
bool vcm_mirror(uint64_t, uint64_t);
bool vcm_copy_layout(uint64_t, uint64_t *);
bool vcm_release(uint64_t);
bool vcm_deliver(uint64_t, uint64_t *);
bool vcm_planar_formats(uint64_t, uint64_t *);
bool vcm_output_layout(uint64_t, uint64_t *);
bool vcm_output_layout_ref(uint64_t, uint64_t *);
#endif
