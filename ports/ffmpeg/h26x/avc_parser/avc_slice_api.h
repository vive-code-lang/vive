/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_SLICE_API_H
#define VIVE_AVC_SLICE_API_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_parse_slice(uint64_t ctx, uint64_t idr, uint64_t ref, uint64_t recovery);
#endif

bool vaps_ue_long(uint64_t ctx, uint64_t *value);
bool vaps_ue31(uint64_t ctx, uint64_t *value);
bool vaps_ue(uint64_t ctx, uint64_t *value);
bool vaps_se(uint64_t ctx, uint64_t *value);
bool vaps_idr_reset(uint64_t ctx);
bool vaps_bits(uint64_t ctx, uint64_t count, uint64_t *value);
bool vaps_picture_type(uint64_t ctx, uint64_t kind, uint64_t key);
bool vaps_pps_range_error(uint64_t ctx, uint64_t id);
bool vaps_select_pps(uint64_t ctx, uint64_t id);
bool vaps_coding(uint64_t ctx, uint64_t *mbw, uint64_t *mbh, uint64_t *left,
                 uint64_t *right, uint64_t *top, uint64_t *bottom, uint64_t *depth,
                 uint64_t *chroma, uint64_t *framebits, uint64_t *frameonly,
                 uint64_t *refs, uint64_t *listrefs);
bool vaps_image(uint64_t ctx, uint64_t number, uint64_t cw, uint64_t ch, uint64_t w,
                uint64_t h, uint64_t fmt, uint64_t key);
bool vaps_poc_inputs(uint64_t ctx, uint64_t *mode, uint64_t *width, uint64_t *present,
                     uint64_t *zero, uint64_t *lsb, uint64_t *lower, uint64_t *d0, uint64_t *d1);
bool vaps_compute_poc(uint64_t ctx, uint64_t structure, uint64_t lsb, uint64_t lower,
                      uint64_t d0, uint64_t d1, uint64_t *top, uint64_t *bottom,
                      uint64_t *msb, uint64_t *frameoffset);
bool vaps_mmco(uint64_t ctx, uint64_t *reset);
bool vaps_previous_frame(uint64_t ctx, uint64_t number, uint64_t offset);
bool vaps_previous_ref(uint64_t ctx, uint64_t msb, uint64_t lsb);
bool vaps_timing_present(uint64_t ctx, uint64_t *present);
bool vaps_process_timing(uint64_t ctx);
bool vaps_clear_timing(uint64_t ctx);
bool vaps_presentation_inputs(uint64_t ctx, uint64_t *specified, uint64_t *timing,
                              uint64_t *lastnum, uint64_t *laststruct);
bool vaps_presentation(uint64_t ctx, uint64_t repeat, uint64_t structure, uint64_t order);
bool vaps_previous_field(uint64_t ctx, uint64_t number, uint64_t structure);
bool vaps_clock_inputs(uint64_t ctx, uint64_t *present, uint64_t *tick,
                       uint64_t *scale, uint64_t *build);
bool vaps_frame_rate(uint64_t ctx, uint64_t numerator, uint64_t denominator);
#endif
