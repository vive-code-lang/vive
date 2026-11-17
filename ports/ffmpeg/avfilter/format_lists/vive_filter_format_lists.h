/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FILTER_FORMAT_LISTS_H
#define VIVE_FILTER_FORMAT_LISTS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ffl_contains(uint64_t, uint64_t, uint64_t *);
bool vive_ffl_make_numbers(uint64_t, uint64_t, uint64_t *);
bool vive_ffl_make_layouts(uint64_t, uint64_t *);
bool vive_ffl_all_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ffl_pixels(uint64_t, uint64_t, uint64_t *);
bool vive_ffl_planar(uint64_t, uint64_t *);
bool vive_ffl_empty(uint64_t *);
bool vive_ffl_all_layouts(uint64_t, uint64_t *);
bool vive_ffl_spaces(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ffl_range(uint64_t, uint64_t, uint64_t *);

bool ff_ffl_no_memory(uint64_t *);
bool ff_ffl_free(uint64_t);
bool ff_ffl_number(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_ffl_set_number(uint64_t, uint64_t, uint64_t);
bool ff_ffl_layout_at(uint64_t, uint64_t, uint64_t *);
bool ff_ffl_channels(uint64_t, uint64_t *);
bool ff_ffl_copy_layout(uint64_t, uint64_t, uint64_t *);
bool ff_ffl_clear_layout(uint64_t);
bool ff_ffl_zero_layout(uint64_t);
bool ff_ffl_set_wildcards(uint64_t, uint64_t, uint64_t);
bool ff_ffl_descriptor(uint64_t, uint64_t *);
bool ff_ffl_pixel_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_ffl_pixel_flags(uint64_t *, uint64_t *, uint64_t *);
bool ff_ffl_assert_count(uint64_t, uint64_t);
bool ff_ffl_sample_name(uint64_t, uint64_t *);
bool ff_ffl_sample_bytes(uint64_t, uint64_t *);
bool ff_ffl_sample_planar(uint64_t, uint64_t *);

#define FFL_DECLARE(kind) \
    bool vive_ffl_add_##kind(uint64_t, uint64_t, uint64_t *); \
    bool vive_ffl_ref_##kind(uint64_t, uint64_t, uint64_t *); \
    bool vive_ffl_unref_##kind(uint64_t); \
    bool vive_ffl_move_##kind(uint64_t, uint64_t); \
    bool ff_ffl_new_##kind(uint64_t *); \
    bool ff_ffl_slot_##kind(uint64_t, uint64_t *); \
    bool ff_ffl_point_##kind(uint64_t, uint64_t); \
    bool ff_ffl_count_##kind(uint64_t, uint64_t *); \
    bool ff_ffl_set_count_##kind(uint64_t, uint64_t); \
    bool ff_ffl_data_##kind(uint64_t, uint64_t *); \
    bool ff_ffl_set_data_##kind(uint64_t, uint64_t); \
    bool ff_ffl_alloc_data_##kind(uint64_t, uint64_t *); \
    bool ff_ffl_grow_data_##kind(uint64_t, uint64_t, uint64_t *); \
    bool ff_ffl_refs_##kind(uint64_t, uint64_t *, uint64_t *); \
    bool ff_ffl_grow_refs_##kind(uint64_t, uint64_t, uint64_t *); \
    bool ff_ffl_set_refs_##kind(uint64_t, uint64_t, uint64_t); \
    bool ff_ffl_ref_at_##kind(uint64_t, uint64_t, uint64_t *); \
    bool ff_ffl_set_ref_##kind(uint64_t, uint64_t, uint64_t); \
    bool ff_ffl_shift_refs_##kind(uint64_t, uint64_t, uint64_t);
FFL_DECLARE(formats)
FFL_DECLARE(layouts)
#undef FFL_DECLARE
#endif
