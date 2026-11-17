/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SURROUND_SETUP_ABI_H
#define VIVE_SURROUND_SETUP_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_surround_setup_command(uint64_t, uint64_t, uint64_t *);
bool vive_surround_setup_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_surround_setup_levels(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_surround_setup_link(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_surround_setup_spread(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_surround_setup_uninit(uint64_t, uint64_t, uint64_t);
bool vsu_apply_levels(uint64_t, uint64_t);
bool vsu_apply_spread(uint64_t);
bool vsu_cutoff_error(uint64_t);
bool vsu_cutoffs(uint64_t, uint64_t);
bool vsu_layout_error(uint64_t);
bool vsu_level_bank(uint64_t, uint64_t, uint64_t);
bool vsu_plane_free(uint64_t, uint64_t);
bool vsu_plane_new(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsu_scene_new(uint64_t, uint64_t);
bool vsu_scratch_free(uint64_t);
bool vsu_scratch_new(uint64_t, uint64_t *);
bool vsu_select_mode(uint64_t, uint64_t);
bool vsu_storage_free(uint64_t, uint64_t);
bool vsu_transform_bank(uint64_t, uint64_t, uint64_t);
bool vsu_transform_free(uint64_t, uint64_t, uint64_t);
bool vsu_transform_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsu_update_hop(uint64_t);
bool vsu_window_finish(uint64_t, uint64_t, uint64_t);
bool vsu_window_generate(uint64_t, uint64_t *);
bool vsu_window_new(uint64_t, uint64_t);
#endif
