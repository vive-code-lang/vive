/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_SLICE_REFERENCE_H
#define VIVE_AVC_SLICE_REFERENCE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_slice_position(uint64_t job, uint64_t invalid, uint64_t *result);
bool vive_avc_slice_ref_map(uint8_t *row, size_t bytes, uint64_t job, uint64_t list, uint64_t count,
                            uint64_t shorts, uint64_t longs, uint64_t big);
bool vive_avc_slice_publish(uint64_t job, uint64_t patch_error, uint64_t *result);
#endif
bool vvas_ref_buffer(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvas_ref_flags(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvas_ref_source(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvas_setup_build_refs(uint64_t, uint64_t *);
bool vvas_setup_counts(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvas_setup_debug(uint64_t);
bool vvas_setup_direct_refs(uint64_t);
bool vvas_setup_distances(uint64_t);
bool vvas_setup_gray(uint64_t, uint64_t, uint64_t);
bool vvas_setup_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvas_setup_list_count(uint64_t, uint64_t, uint64_t *);
bool vvas_setup_map(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvas_setup_message(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvas_setup_number(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvas_setup_position(uint64_t, uint64_t, uint64_t);
bool vvas_setup_prediction(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvas_setup_ref_gray(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vvas_setup_weights(uint64_t, uint64_t);
#endif
