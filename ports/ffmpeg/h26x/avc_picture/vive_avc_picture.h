/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_PICTURE_H
#define VIVE_FFMPEG_AVC_PICTURE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_avcp_apply_grain(uint64_t, uint64_t, uint64_t *);
bool ff_avcp_buffered(uint64_t, uint64_t *);
bool ff_avcp_clear(uint64_t);
bool ff_avcp_copy_values(uint64_t, uint64_t);
bool ff_avcp_drop_grain(uint64_t);
bool ff_avcp_drop_member(uint64_t, uint64_t);
bool ff_avcp_drop_thread(uint64_t);
bool ff_avcp_end_field(uint64_t);
bool ff_avcp_end_hardware(uint64_t, uint64_t *);
bool ff_avcp_grain_data(uint64_t, uint64_t *);
bool ff_avcp_grain_error(uint64_t, uint64_t, uint64_t);
bool ff_avcp_grain_state(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcp_hardware(uint64_t, uint64_t *);
bool ff_avcp_hardware_error(uint64_t);
bool ff_avcp_mark(uint64_t, uint64_t *);
bool ff_avcp_needs_grain(uint64_t, uint64_t *);
bool ff_avcp_prev_frame(uint64_t);
bool ff_avcp_prev_poc(uint64_t);
bool ff_avcp_progress(uint64_t, uint64_t);
bool ff_avcp_progress_state(uint64_t, uint64_t *, uint64_t *);
bool ff_avcp_ref_grain(uint64_t, uint64_t, uint64_t *);
bool ff_avcp_ref_thread(uint64_t, uint64_t, uint64_t *);
bool ff_avcp_replace_member(uint64_t, uint64_t, uint64_t);
bool ff_avcp_replace_thread(uint64_t, uint64_t, uint64_t *);
bool ff_avcp_start_field(uint64_t, uint64_t *, uint64_t *, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_picture_field_end(uint64_t ctx, uint64_t setup, uint64_t invalid, uint64_t *status);
bool vive_avc_picture_ref(uint64_t target, uint64_t source, uint64_t replace, uint64_t *status);
bool vive_avc_picture_unref(uint64_t pic);
bool vive_avc_picture_view(const uint8_t *source, size_t source_bytes,
                           uint8_t *target, size_t target_bytes,
                           const uint8_t *layout, size_t layout_bytes,
                           const uint8_t *thread, size_t thread_bytes,
                           uint64_t big_endian, uint64_t clear, uint64_t thread_offset);
#endif
#endif
