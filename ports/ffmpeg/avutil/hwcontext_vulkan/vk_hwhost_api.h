/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VKHWH_API_H
#define VIVE_VKHWH_API_H
#include <stdbool.h>
#include <stdint.h>
bool ff_vkhwh_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwh_lock(uint64_t);
bool ff_vkhwh_unlock(uint64_t);
bool ff_vkhwh_layout(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwh_allowed(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwh_append(uint64_t, uint64_t, uint64_t);
bool ff_vkhwh_wait(uint64_t, uint64_t);
bool ff_vkhwh_change(uint64_t, uint64_t);
bool ff_vkhwh_plane(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwh_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkhwh_copy(uint64_t, uint64_t, uint64_t *);
#endif
