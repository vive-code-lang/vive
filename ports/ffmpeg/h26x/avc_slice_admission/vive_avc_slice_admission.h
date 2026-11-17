/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_SLICE_ADMISSION_H
#define VIVE_AVC_SLICE_ADMISSION_H
#include "vive_avc_slice_header.h"
#include "vive_avc_slice_reference.h"
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_queue_slice(uint64_t, uint64_t, uint64_t *);
bool vive_avc_slice_type_index(uint64_t, uint64_t, uint64_t *);
#endif
bool vvas_queue_begin(uint64_t, uint64_t *);
bool vvas_queue_header(uint64_t, uint64_t *);
bool vvas_queue_coded(uint64_t, uint64_t *, uint64_t *);
bool vvas_queue_clear_refs(uint64_t);
bool vvas_queue_counts(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vvas_queue_pending(uint64_t, uint64_t *, uint64_t *);
bool vvas_queue_select_first(uint64_t);
bool vvas_queue_picture(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvas_queue_field_end(uint64_t, uint64_t *);
bool vvas_queue_progress(uint64_t, uint64_t);
bool vvas_queue_release(uint64_t);
bool vvas_queue_discard(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvas_queue_params(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvas_queue_field_start(uint64_t, uint64_t, uint64_t *);
bool vvas_queue_field_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvas_queue_init(uint64_t, uint64_t *);
bool vvas_queue_append(uint64_t);
bool vvas_queue_notice(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
