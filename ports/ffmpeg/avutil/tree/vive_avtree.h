/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_AVTREE_H
#define FFMPEG_VIVE_AVTREE_H
#include <stdbool.h>
#include <stdint.h>

bool vive_av_tree_change(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_av_tree_find_value(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_av_tree_free(uint64_t);
bool vive_av_tree_rotation(uint64_t, uint64_t, uint64_t *);
bool vive_av_tree_walk(uint64_t, uint64_t);
bool ff_vive_tree_balance(uint64_t, uint64_t *);
bool ff_vive_tree_child(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tree_compare(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tree_element(uint64_t, uint64_t *);
bool ff_vive_tree_range(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tree_release(uint64_t);
bool ff_vive_tree_set_balance(uint64_t, uint64_t);
bool ff_vive_tree_set_child(uint64_t, uint64_t, uint64_t);
bool ff_vive_tree_set_element(uint64_t, uint64_t);
bool ff_vive_tree_visit(uint64_t, uint64_t);
#endif
