/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_FRAMES_H
#define VIVE_FFMPEG_AVC_FRAMES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_frame_color(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_frame_plane(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_frame_scratch(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_frame_allocate(uint64_t, uint64_t *);
bool vive_avc_frame_release(uint64_t, uint64_t);
bool vive_avc_frame_start(uint64_t, uint64_t *);
#endif
bool vvaft_scratch(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvaft_free_scratch(uint64_t, uint64_t);
bool vvaft_dimensions(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vvaft_new_pool(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvaft_free_pool(uint64_t, uint64_t);
bool vvaft_picture_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vvaft_attach_side(uint64_t, uint64_t *);
bool vvaft_picture_buffer(uint64_t, uint64_t, uint64_t *);
bool vvaft_grain_buffer(uint64_t, uint64_t *);
bool vvaft_hardware_buffer(uint64_t, uint64_t *);
bool vvaft_flags_pool(uint64_t, uint64_t *);
bool vvaft_flags_buffer(uint64_t, uint64_t *);
bool vvaft_gray_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvaft_neutral_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvaft_have_pools(uint64_t, uint64_t *);
bool vvaft_table_pair(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvaft_bind_tables(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvaft_picture_grid(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvaft_discard_picture(uint64_t);
bool vvaft_color_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvaff_dpb_count(uint64_t, uint64_t *);
bool vvaff_dpb(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vvaff_release(uint64_t, uint64_t);
bool vvaff_admissible(uint64_t, uint64_t *);
bool vvaff_fail_start(uint64_t, uint64_t, uint64_t *);
bool vvaff_clear_current(uint64_t);
bool vvaff_slot(uint64_t, uint64_t);
bool vvaff_start_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t
    *);
bool vvaff_set_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvaff_reset_buffers(uint64_t, uint64_t *);
bool vvaff_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvaff_slice_pitch(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvaff_error_frame(uint64_t);
bool vvaff_put_offset(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvaff_final_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vvaff_final_picture(uint64_t, uint64_t);
bool vvaff_encoder(uint64_t, uint64_t);
#endif
