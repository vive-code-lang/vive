/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FILTER_NEGOTIATION_H
#define VIVE_FILTER_NEGOTIATION_H
#include <stdbool.h>
#include <stdint.h>

bool vive_neg_merge_numbers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_neg_merge_layouts(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_neg_check_numbers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_neg_check_layouts(uint64_t, uint64_t *);
bool vive_neg_print(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_neg_mergers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_neg_shape(uint64_t layout, uint64_t list, uint64_t *count, uint64_t *refs,
                       uint64_t *all, uint64_t *counts);
bool ff_vive_neg_number(uint64_t list, uint64_t at, uint64_t *value);
bool ff_vive_neg_put_number(uint64_t list, uint64_t at, uint64_t value);
bool ff_vive_neg_set_count(uint64_t layout, uint64_t list, uint64_t count);
bool ff_vive_neg_pixel(uint64_t fmt, uint64_t *alpha, uint64_t *chroma);
bool ff_vive_neg_grow_refs(uint64_t layout, uint64_t keep, uint64_t count, uint64_t *ok);
bool ff_vive_neg_retarget(uint64_t layout, uint64_t keep, uint64_t pos, uint64_t drop, uint64_t index);
bool ff_vive_neg_set_refs(uint64_t layout, uint64_t keep, uint64_t count);
bool ff_vive_neg_release(uint64_t layout, uint64_t list);
bool ff_vive_neg_layout_items(uint64_t list, uint64_t *data);
bool ff_vive_neg_layout_at(uint64_t items, uint64_t index, uint64_t *value);
bool ff_vive_neg_layout_props(uint64_t value, uint64_t *known, uint64_t *channels, uint64_t *valid);
bool ff_vive_neg_layout_equal(uint64_t a, uint64_t b, uint64_t *equal);
bool ff_vive_neg_new_layouts(uint64_t count, uint64_t *data);
bool ff_vive_neg_copy_layout(uint64_t dest, uint64_t src, uint64_t *rc);
bool ff_vive_neg_clear_layout(uint64_t value);
bool ff_vive_neg_free_items(uint64_t values);
bool ff_vive_neg_set_items(uint64_t list, uint64_t values, uint64_t count);
bool ff_vive_neg_space(uint64_t sink);
bool ff_vive_neg_print_item(uint64_t sink, uint64_t list, uint64_t mode, uint64_t at);
#endif
