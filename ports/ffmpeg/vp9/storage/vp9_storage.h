/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_STORAGE_H
#define VIVE_VP9_STORAGE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vp9_context_layout(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                             uint64_t *, uint64_t *, uint64_t *);
bool vive_vp9_release_tiles(uint64_t, uint64_t);
bool ff_vive_vp9_discard_tile(uint64_t, uint64_t);
bool vive_vp9_activate_workspace(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t *result);
bool ff_vive_vp9_reset_storage_dsp(uint64_t, uint64_t);
bool vive_vp9_block_buffers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *result);
bool ff_vive_vp9_allocate_tile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t *);
bool ff_vive_vp9_record_storage_pass(uint64_t, uint64_t);
bool vive_vp9_acquire_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *result);
bool ff_vive_vp9_acquire_pixels(uint64_t, uint64_t *);
bool ff_vive_vp9_resize_pool(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_acquire_maps(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_acquire_private(uint64_t, uint64_t *);
bool ff_vive_vp9_undo_acquire(uint64_t);
bool vive_vp9_finish_decoder(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_clear_working_picture(uint64_t, uint64_t);
bool ff_vive_vp9_clear_map_pool(uint64_t);
bool ff_vive_vp9_clear_reference(uint64_t, uint64_t);
bool ff_vive_vp9_clear_next_reference(uint64_t, uint64_t);
bool ff_vive_vp9_clear_archived_picture(uint64_t, uint64_t);
bool ff_vive_vp9_discard_workspace(uint64_t);
bool ff_vive_vp9_close_progress(uint64_t);
bool ff_vive_vp9_close_frame_parser(uint64_t);
bool ff_vive_vp9_discard_workers(uint64_t);
bool ff_vive_vp9_flush_frame_parser(uint64_t);
bool ff_vive_vp9_flush_hardware(uint64_t);
bool vive_vp9_start_decoder(uint64_t, uint64_t, uint64_t *result);
bool ff_vive_vp9_open_frame_parser(uint64_t, uint64_t *);
bool ff_vive_vp9_open_progress(uint64_t, uint64_t *);
bool vive_vp9_inherit_frames(uint64_t);
bool ff_vive_vp9_sync_working_picture(uint64_t, uint64_t);
bool ff_vive_vp9_inherit_next_reference(uint64_t, uint64_t);
bool ff_vive_vp9_inherit_pool_header(uint64_t);
bool ff_vive_vp9_sync_archived_picture(uint64_t, uint64_t);
bool ff_vive_vp9_inherit_codec_state(uint64_t);
bool vive_vp9_export_block_parameters(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t,
                                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                      uint64_t, uint64_t, uint64_t, uint64_t *result);
bool ff_vive_vp9_count_tile_descriptors(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_create_frame_parameters(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_read_descriptor(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                                 uint64_t *);
bool ff_vive_vp9_store_block_parameters(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                        uint64_t);
#endif
