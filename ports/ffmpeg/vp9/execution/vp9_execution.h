/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_EXECUTION_H
#define VIVE_VP9_EXECUTION_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vp9_tile_contexts(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *,
                            size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t);
bool vive_vp9_prediction_border(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_vp9_clear_filter_mask(uint8_t *, size_t);
bool vive_vp9_parallel_probabilities(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_vp9_accumulate_tile(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_vp9_decode_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *result);
bool ff_vive_vp9_read_packet(uint64_t, uint64_t *);
bool ff_vive_vp9_fragment_done(uint64_t);
bool ff_vive_vp9_picture_diagnostic(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_read_header(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vp9_has_reference(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_stage_ref(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_setup_done(uint64_t);
bool ff_vive_vp9_await_existing(uint64_t, uint64_t);
bool ff_vive_vp9_deliver_picture(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_picture_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                               uint64_t *);
bool ff_vive_vp9_save_history(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_alloc_current(uint64_t, uint64_t *);
bool ff_vive_vp9_attach_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                                uint64_t *, uint64_t *);
bool ff_vive_vp9_drop_segments(uint64_t);
bool ff_vive_vp9_hw_step(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_hw_ref(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_alloc_tiles(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_store_parallel_prob(uint64_t);
bool ff_vive_vp9_init_tile_sync(uint64_t, uint64_t);
bool ff_vive_vp9_restore_tile(uint64_t, uint64_t);
bool ff_vive_vp9_run_tiles(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_add_counts(uint64_t, uint64_t);
bool ff_vive_vp9_adapt_picture(uint64_t);
bool ff_vive_vp9_set_pass(uint64_t, uint64_t);
bool ff_vive_vp9_tile_error(uint64_t, uint64_t *);
bool ff_vive_vp9_export_picture(uint64_t, uint64_t *);
bool ff_vive_vp9_complete_picture(uint64_t);
bool ff_vive_vp9_publish_ref(uint64_t, uint64_t);
bool vive_vp9_serial_tiles(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *result);
bool ff_vive_vp9_grid_limits(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vp9_open_range(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_start_column(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_reset_left(uint64_t, uint64_t);
bool ff_vive_vp9_select_range(uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_run_superblock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vp9_keep_border(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_deblock_superblock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_complete_row(uint64_t, uint64_t, uint64_t);
bool vive_vp9_tile_packets(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *result);
bool vive_vp9_slice_column(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *result);
bool vive_vp9_filter_worker(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_wait_row(uint64_t, uint64_t, uint64_t);
#endif
