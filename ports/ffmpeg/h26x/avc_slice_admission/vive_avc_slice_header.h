/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_SLICE_HEADER_H
#define VIVE_AVC_SLICE_HEADER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_slice_header(const uint8_t *data, size_t bytes, uint64_t job, uint64_t start,
                           uint64_t limit, uint64_t nal, uint64_t reference, uint64_t first,
                           uint64_t explode, uint64_t invalid, uint64_t *finish, uint64_t *result);
#endif
bool vvas_header_entropy_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vvas_header_find_pps(uint64_t, uint64_t *);
bool vvas_header_first_mb(uint64_t, uint64_t);
bool vvas_header_idr(uint64_t, uint64_t);
bool vvas_header_marking(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvas_header_mode(uint64_t, uint64_t, uint64_t);
bool vvas_header_model(uint64_t, uint64_t);
bool vvas_header_notice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvas_header_number(uint64_t, uint64_t);
bool vvas_header_poc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvas_header_poc_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvas_header_pps_id(uint64_t, uint64_t);
bool vvas_header_qp(uint64_t, uint64_t);
bool vvas_header_redundancy(uint64_t, uint64_t);
bool vvas_header_reference_count(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvas_header_reorder(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvas_header_reset_delta(uint64_t);
bool vvas_header_reset_field(uint64_t);
bool vvas_header_reset_marking(uint64_t);
bool vvas_header_reset_refs(uint64_t);
bool vvas_header_shape(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvas_header_shape_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvas_header_spatial(uint64_t, uint64_t);
bool vvas_header_weight_inputs(uint64_t, uint64_t *, uint64_t *);
bool vvas_header_weights(uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
