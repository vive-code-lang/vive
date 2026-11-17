/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_OPT_LOOKUP_H
#define VIVE_AVUTIL_OPT_LOOKUP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ff_opt_equal(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_ff_av_opt_next(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_opt_find(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_ff_av_opt_flag(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_opt_ptr(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_opt_default_by_name(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_opt_class(uint64_t, uint64_t *);
bool ff_vive_opt_first(uint64_t, uint64_t *);
bool ff_vive_opt_name(uint64_t, uint64_t *);
bool ff_vive_opt_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_opt_equal_cstr(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_opt_child(uint64_t, uint64_t, uint64_t *);
bool ff_vive_opt_child_class(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_opt_lookup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_opt_read_int(uint64_t, uint64_t, uint64_t *);
bool ff_vive_opt_mask(uint64_t, uint64_t *);
bool ff_vive_opt_default(uint64_t, uint64_t, uint64_t *);
#endif
