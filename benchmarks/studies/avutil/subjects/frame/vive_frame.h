/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FRAME_H
#define VIVE_FRAME_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_frame_extent_overlap(uint64_t a, uint64_t b, uint64_t *common);
bool vive_frame_alloc(uint64_t *frame);
bool vive_frame_unref(uint64_t frame, uint64_t *result);
bool vive_frame_free(uint64_t slot, uint64_t *result);
bool vive_frame_move(uint64_t dst, uint64_t src, uint64_t *result);
bool vive_frame_ref(uint64_t dst, uint64_t src, uint64_t *status);
bool vive_frame_replace(uint64_t dst, uint64_t src, uint64_t *status);
bool vive_frame_clone(uint64_t src, uint64_t *result);
#endif

bool vive_f_shell_new(uint64_t *frame);
bool vive_f_free_shell(uint64_t frame);
bool vive_f_slot_load(uint64_t slot, uint64_t *ptr);
bool vive_f_free_slot(uint64_t slot);
bool vive_f_defaults(uint64_t frame);
bool vive_f_shape(uint64_t frame, uint64_t *fixed, uint64_t *extra, uint64_t *array);
bool vive_f_plane_slot(uint64_t frame, uint64_t i, uint64_t *slot);
bool vive_f_hw_slot(uint64_t frame, uint64_t *slot);
bool vive_f_opaque_slot(uint64_t frame, uint64_t *slot);
bool vive_f_retain(uint64_t ref, uint64_t *held);
bool vive_f_store(uint64_t slot, uint64_t held);
bool vive_f_release(uint64_t ref);
bool vive_f_drop_slot(uint64_t slot);
bool vive_f_replace_slot(uint64_t slot, uint64_t ref, uint64_t *status);
bool vive_f_drop_sides(uint64_t frame);
bool vive_f_drop_meta(uint64_t frame);
bool vive_f_drop_private(uint64_t frame);
bool vive_f_drop_layout(uint64_t frame);
bool vive_f_free_extra(uint64_t frame);
bool vive_f_clear_count(uint64_t frame);
bool vive_f_external_data(uint64_t frame, uint64_t *external);
bool vive_f_free_data(uint64_t frame);
bool vive_f_set_inline(uint64_t frame);
bool vive_f_copy_basic(uint64_t dst, uint64_t src);
bool vive_f_copy_meta(uint64_t dst, uint64_t src);
bool vive_f_side_count(uint64_t src, uint64_t *count);
bool vive_f_side_info(uint64_t dst, uint64_t src, uint64_t i, uint64_t *side, uint64_t *panscan, uint64_t *equal, uint64_t *buf);
bool vive_f_add_side(uint64_t dst, uint64_t side, uint64_t ref, uint64_t *attached);
bool vive_f_side_meta(uint64_t dst, uint64_t src);
bool vive_f_copy_private(uint64_t dst, uint64_t src);
bool vive_f_copy_layout(uint64_t dst, uint64_t src, uint64_t *status);
bool vive_f_get_buffer(uint64_t frame, uint64_t *status);
bool vive_f_copy_pixels(uint64_t dst, uint64_t src, uint64_t *status);
bool vive_f_has_data(uint64_t frame, uint64_t *present);
bool vive_f_alloc_extra(uint64_t frame, uint64_t count);
bool vive_f_resize_extra(uint64_t frame, uint64_t count, uint64_t kept);
bool vive_f_channel_extent(uint64_t frame, uint64_t *channels, uint64_t *limit);
bool vive_f_dup_data(uint64_t dst, uint64_t src, uint64_t count);
bool vive_f_copy_views(uint64_t dst, uint64_t src);
bool vive_f_move_fields(uint64_t dst, uint64_t src);
bool vive_f_error(uint64_t invalid, uint64_t *status);
#endif
