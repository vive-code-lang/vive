/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_REORDER_H
#define VIVE_VP9_REORDER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vp9_order_fetch(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vp9_order_allocate(uint64_t, uint64_t *);
bool ff_vp9_order_initialize(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vp9_order_facts(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vp9_order_update(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vp9_order_free(uint64_t);
bool ff_vp9_order_forward(uint64_t, uint64_t, uint64_t);
bool ff_vp9_order_show(uint64_t, uint64_t, uint64_t);
bool ff_vp9_order_log_input(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vp9_order_log_output(uint64_t, uint64_t, uint64_t);
bool ff_vp9_order_reject(uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp9_reorder_admit(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *);
bool vive_vp9_reorder_filter(uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_vp9_reorder_flush(uint8_t *, size_t);
bool vive_vp9_reorder_show(uint8_t *, size_t, uint64_t, uint64_t);
#endif
#endif
