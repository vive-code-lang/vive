/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WEAVE_H
#define VIVE_WEAVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_weave_query(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_weave_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_weave_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_weave_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_weave_uninit(uint64_t);
bool vive_weave_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_weave_rows_within(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_weave_formats(uint64_t, uint64_t, uint64_t *);
bool ff_vive_weave_link(uint64_t, uint64_t, uint64_t);
bool ff_vive_weave_rates(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_weave_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_weave_take(uint64_t, uint64_t *);
bool ff_vive_weave_save(uint64_t, uint64_t);
bool ff_vive_weave_alloc(uint64_t, uint64_t *);
bool ff_vive_weave_props(uint64_t, uint64_t, uint64_t *);
bool ff_vive_weave_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_weave_view(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_weave_execute(uint64_t, uint64_t);
bool ff_vive_weave_stamp(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_weave_set(uint64_t, uint64_t, uint64_t);
bool ff_vive_weave_free(uint64_t);
bool ff_vive_weave_send(uint64_t, uint64_t, uint64_t *);
bool ff_vive_weave_plane(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_weave_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
