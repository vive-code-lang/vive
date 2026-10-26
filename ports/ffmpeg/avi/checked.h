/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_AVI_CHECKED_H
#define VIVE_AVI_CHECKED_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_avi_chunk(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_avi_track(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_avi_video(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_avi_video_packet(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_pcm(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_avi_stream_tag(uint64_t,uint64_t *,uint64_t *);
bool vive_avi_packet(uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_avi_rescale(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_idx1(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_avi_odml(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_avi_leaf(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_avi_super(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_avi_write_chunk(uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_write_idx1(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_write_leaf(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_write_super(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_write_odml(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_main_values(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_stream_values(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_index_coverage(uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avi_index_bitrate(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
#endif
