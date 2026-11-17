/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DECODE_SLICE_H
#define VIVE_AVC_DECODE_SLICE_H
#include <stdbool.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_decode_slice(uint64_t job, uint64_t *result);
#endif
bool vds_start(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *rx, uint64_t *ry,
               uint64_t *next, uint64_t *filter);
bool vds_geometry(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *count,
                  uint64_t *mbaff, uint64_t *field, uint64_t *bottom);
bool vds_options(uint64_t job, uint64_t *cabac, uint64_t *postpone, uint64_t *complex_picture,
                 uint64_t *check_previous, uint64_t *truncated, uint64_t *aggressive);
bool vds_scratch(uint64_t job, uint64_t *status);
bool vds_begin(uint64_t job, uint64_t filter, uint64_t complex);
bool vds_prev_complete(uint64_t job, uint64_t index, uint64_t *done);
bool vds_mark_error(uint64_t job);
bool vds_cabac_start(uint64_t job, uint64_t *status);
bool vds_cabac_states(uint64_t job);
bool vds_cabac_mb(uint64_t job, uint64_t *status);
bool vds_cavlc_mb(uint64_t job, uint64_t *status);
bool vds_reconstruct(uint64_t job);
bool vds_xy(uint64_t job, uint64_t x, uint64_t y);
bool vds_cabac_end(uint64_t job, uint64_t *eos, uint64_t *remaining);
bool vds_cavlc_end(uint64_t job, uint64_t *remaining, uint64_t *skip_run);
bool vds_filter(uint64_t job, uint64_t start, uint64_t end);
bool vds_neighbor(uint64_t job, uint64_t above, uint64_t *same);
bool vds_interlaced(uint64_t job, uint64_t above, uint64_t *field);
bool vds_field(uint64_t job, uint64_t flag);
bool vds_draw(uint64_t job, uint64_t top, uint64_t lines);
bool vds_can_report(uint64_t job, uint64_t *yes);
bool vds_progress(uint64_t job, uint64_t last, uint64_t bottom);
bool vds_er_enabled(uint64_t job, uint64_t *enabled);
bool vds_er(uint64_t job, uint64_t x, uint64_t y, uint64_t error);
bool vds_log(uint64_t job, uint64_t kind, uint64_t value);
bool vds_restore(uint64_t job, uint64_t filter);
#endif
