/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VIDEO_IDENTITY_H
#define VIVE_VIDEO_IDENTITY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_identity_pixels(const uint8_t *master, size_t master_bytes, const uint8_t *ref, size_t ref_bytes,
                          uint64_t origin_a, uint64_t origin_b, uint64_t stride_a, uint64_t stride_b,
                          uint64_t rows, uint64_t width, uint64_t wide, uint64_t big, uint64_t msad,
                          uint64_t vector_bytes, uint64_t *score);
bool vive_identity_config(uint64_t ctx, uint8_t *state, size_t state_bytes, const uint8_t *depths,
                          size_t depths_bytes, const uint8_t *mapping, size_t mapping_bytes,
                          const uint8_t *name, size_t name_bytes, uint64_t threads, uint64_t planes,
                          uint64_t width, uint64_t height, uint64_t main_w, uint64_t main_h,
                          uint64_t shift_w, uint64_t shift_h, uint64_t rgb, uint64_t cpu, uint64_t invalid,
                          uint64_t no_memory, uint64_t *code);
bool vive_identity_output(uint64_t ctx, uint64_t *code);
bool vive_identity_slice(uint64_t event, const uint8_t *state, size_t state_bytes, uint64_t worker,
                         uint64_t workers);
bool vive_identity_event(uint64_t event, uint8_t *state, size_t state_bytes, uint64_t *code);
bool vive_identity_close(uint64_t ctx, uint64_t report, const uint8_t *state, size_t state_bytes);

bool vid_alloc_row(uint64_t, uint64_t, uint64_t);
bool vid_alloc_scores(uint64_t, uint64_t);
bool vid_copy_link(uint64_t);
bool vid_execute(uint64_t, uint64_t);
bool vid_free_row(uint64_t, uint64_t);
bool vid_free_scores(uint64_t);
bool vid_get_pair(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vid_metadata(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vid_read_score(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vid_report_final(uint64_t, uint64_t, uint64_t, uint64_t);
bool vid_report_plane(uint64_t, uint64_t, uint64_t);
bool vid_send_frame(uint64_t, uint64_t *);
bool vid_set_timebase(uint64_t, uint64_t *, uint64_t *);
bool vid_size_error(uint64_t);
bool vid_sync_config(uint64_t, uint64_t *);
bool vid_sync_done(uint64_t);
bool vid_sync_start(uint64_t, uint64_t *);
bool vid_tile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vid_warn_timebase(uint64_t);
#endif
