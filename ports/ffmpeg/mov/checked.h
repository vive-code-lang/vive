/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MOV_CHECKED_H
#define VIVE_MOV_CHECKED_H
#include "mov.h"
#define MOV_U uint64_t
bool vive_mov_box(const uint8_t *,size_t,MOV_U,MOV_U *,MOV_U *,MOV_U *);
bool vive_mov_media_header(const uint8_t *,size_t,MOV_U *,MOV_U *);
bool vive_mov_track_id(const uint8_t *,size_t,MOV_U *);
bool vive_mov_full_table(const uint8_t *,size_t,MOV_U,MOV_U *);
bool vive_mov_sizes(const uint8_t *,size_t,MOV_U,MOV_U *,MOV_U *,MOV_U *);
bool vive_mov_sample_size(const uint8_t *,size_t,MOV_U,MOV_U,MOV_U,MOV_U,MOV_U *);
bool vive_mov_stsc(const uint8_t *,size_t,MOV_U,MOV_U *,MOV_U *);
bool vive_mov_runs(const uint8_t *,size_t,MOV_U,MOV_U *,MOV_U *);
bool vive_mov_offset(const uint8_t *,size_t,MOV_U,MOV_U,MOV_U *);
bool vive_mov_edit(const uint8_t *,size_t,MOV_U,MOV_U *,MOV_U *);
bool vive_mov_video_desc(const uint8_t *,size_t,MOV_U *,MOV_U *);
bool vive_mov_avcc(const uint8_t *,size_t,MOV_U *);
bool vive_mov_descriptor(const uint8_t *,size_t,MOV_U,MOV_U,MOV_U *,MOV_U *,MOV_U *);
bool vive_mov_aac_config(const uint8_t *,size_t,MOV_U *,MOV_U *,MOV_U *,MOV_U *);
bool vive_mov_tfhd(const uint8_t *,size_t,MOV_U,MOV_U,MOV_U,MOV_U *,MOV_U *,MOV_U *,MOV_U *,MOV_U *,MOV_U *);
bool vive_mov_tfdt(const uint8_t *,size_t,MOV_U *);
bool vive_mov_trun(const uint8_t *,size_t,MOV_U *,MOV_U *,MOV_U *,MOV_U *,MOV_U *,MOV_U *);
bool vive_mov_fragment_sample(const uint8_t *,size_t,MOV_U,MOV_U,MOV_U,MOV_U,MOV_U,MOV_U *,MOV_U *,MOV_U *,MOV_U *);
bool vive_mov_data_offset(MOV_U,MOV_U,MOV_U *);
bool vive_mov_fragment_step(MOV_U,MOV_U,MOV_U,MOV_U,MOV_U,MOV_U,MOV_U *,MOV_U *,MOV_U *,MOV_U *);
bool vive_mov_aac_edit_bounds(MOV_U,MOV_U,MOV_U,MOV_U *,MOV_U *);
bool vive_mov_aac_edit_sample(MOV_U,MOV_U,MOV_U,MOV_U,MOV_U,MOV_U,MOV_U *,MOV_U *,MOV_U *,MOV_U *);
bool vive_mov_seek_index(MOV_U,MOV_U,MOV_U,MOV_U *);
bool vive_av_rescale_rnd(MOV_U,MOV_U,MOV_U,MOV_U,MOV_U *);
bool vive_mov_adts(uint8_t *,size_t,MOV_U,MOV_U,MOV_U,MOV_U *);
#undef MOV_U
#endif
