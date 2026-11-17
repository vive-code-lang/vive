/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_RANGES_H
#define VIVE_OPT_RANGES_H
#include <stdbool.h>
#include <stdint.h>
bool vive_ff_opt_range_bounds(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ff_av_opt_ranges_default(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_opt_ranges_query(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_opt_ranges_free(uint64_t);
bool ff_vive_ranges_allocate(uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ranges_lookup(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ranges_set_pointer(uint64_t, uint64_t);
bool ff_vive_ranges_release(uint64_t);
bool ff_vive_ranges_fill(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ranges_callback(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ranges_default(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ranges_set_components(uint64_t, uint64_t);
bool ff_vive_ranges_inspect(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ranges_slot(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ranges_release_pointer(uint64_t);
#endif
