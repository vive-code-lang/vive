/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_VALUES_H
#define VIVE_OPT_VALUES_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ff_media_set(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_media_get(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t *);
bool vive_ff_media_in_range(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_media_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_media_find(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_media_properties(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_media_put32(uint64_t, uint64_t, uint64_t);
bool ff_vive_media_copy32(uint64_t, uint64_t, uint64_t);
bool ff_vive_media_layout_copy(uint64_t, uint64_t, uint64_t *);
bool ff_vive_media_type_error(uint64_t, uint64_t, uint64_t);
bool ff_vive_media_size_error(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_media_format_error(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
