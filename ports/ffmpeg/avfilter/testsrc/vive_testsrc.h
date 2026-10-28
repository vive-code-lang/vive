/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TESTSRC_H
#define VIVE_TESTSRC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_allrgb_row(uint8_t *, size_t, uint64_t);
bool vive_allyuv_row(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);

bool vive_allrgb_init(uint64_t, uint64_t, uint64_t);
bool vive_allrgb_config(uint64_t, uint64_t, uint64_t);
bool vive_allrgb_paint(uint64_t);
bool vive_allrgb_uninit(uint64_t);
bool vive_allrgb_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_allrgb_start(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_allrgb_configured(uint64_t, uint64_t, uint64_t);
bool ff_vive_allrgb_map(uint64_t);
bool ff_vive_allrgb_wanted(uint64_t, uint64_t *);
bool ff_vive_allrgb_end(uint64_t, uint64_t, uint64_t);
bool ff_vive_allrgb_drop_cache(uint64_t);
bool ff_vive_allrgb_drop_lut(uint64_t);
bool ff_vive_allrgb_reset(uint64_t);
bool ff_vive_allrgb_get_frame(uint64_t, uint64_t *);
bool ff_vive_allrgb_store_cache(uint64_t, uint64_t);
bool ff_vive_allrgb_clone(uint64_t, uint64_t *);
bool ff_vive_allrgb_free(uint64_t);
bool ff_vive_allrgb_fill(uint64_t, uint64_t);
bool ff_vive_allrgb_row_at(uint64_t, uint64_t, uint64_t);
bool ff_vive_allrgb_flags(uint64_t, uint64_t *);
bool ff_vive_allrgb_stamp(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_allrgb_advance(uint64_t, uint64_t, uint64_t);
bool ff_vive_allrgb_advance_limit(uint64_t, uint64_t);
bool ff_vive_allrgb_send(uint64_t, uint64_t, uint64_t *);
#endif
