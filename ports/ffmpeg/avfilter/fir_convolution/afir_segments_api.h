/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AFIR_SEGMENTS_API_H
#define VIVE_AFIR_SEGMENTS_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_afir_convert_coeffs(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afir_segment_free(uint64_t, uint64_t);
bool vive_afir_copy_taps(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);

bool vafs_limits(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vafs_maxp(uint64_t, uint64_t);
bool vafs_slot(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vafs_publish(uint64_t, uint64_t, uint64_t, uint64_t);
bool vafs_shape(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vafs_alloc_transforms(uint64_t, uint64_t, uint64_t);
bool vafs_has_transforms(uint64_t, uint64_t, uint64_t *);
bool vafs_open_transform(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vafs_close_transform(uint64_t, uint64_t, uint64_t);
bool vafs_free_transforms(uint64_t, uint64_t);
bool vafs_reset(uint64_t);
bool vafc_state(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                uint64_t *, uint64_t *);
bool vafc_queued(uint64_t, uint64_t, uint64_t *);
bool vafc_taps(uint64_t, uint64_t, uint64_t);
bool vafc_loaded(uint64_t, uint64_t, uint64_t *);
bool vafc_consume(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vafc_lengths(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vafc_free_normal(uint64_t, uint64_t);
bool vafc_alloc_normal(uint64_t, uint64_t, uint64_t);
bool vafc_report(uint64_t, uint64_t);
bool vafc_measure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vafc_gain(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vafc_set_gain(uint64_t, uint64_t, uint64_t, uint64_t);
bool vafc_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vafc_segments(uint64_t, uint64_t, uint64_t *);
bool vafc_segment(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vafc_transform(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vafc_ready(uint64_t, uint64_t);

#define VIVE_AFIR_CURSOR_API(name) \
    bool vafs_alloc_##name(uint64_t, uint64_t); \
    bool vafs_free_##name(uint64_t)
VIVE_AFIR_CURSOR_API(part_index);
VIVE_AFIR_CURSOR_API(output_offset);
#undef VIVE_AFIR_CURSOR_API

#define VIVE_AFIR_FRAME_API(name) \
    bool vafs_alloc_##name(uint64_t, uint64_t, uint64_t); \
    bool vafs_free_##name(uint64_t)
VIVE_AFIR_FRAME_API(sumin);
VIVE_AFIR_FRAME_API(sumout);
VIVE_AFIR_FRAME_API(blockout);
VIVE_AFIR_FRAME_API(tempin);
VIVE_AFIR_FRAME_API(tempout);
VIVE_AFIR_FRAME_API(buffer);
VIVE_AFIR_FRAME_API(input);
VIVE_AFIR_FRAME_API(output);
VIVE_AFIR_FRAME_API(coeff);
#undef VIVE_AFIR_FRAME_API
#endif
