/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_HWSYNC_API_H
#define VIVE_VK_HWSYNC_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vkhws_chroma(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vkhws_extent(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkhws_image_usage(uint64_t, uint64_t *);
bool ff_vkhws_attributes(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkhws_host_layout_count(uint64_t, uint64_t *);
bool ff_vkhws_host_layout(uint64_t, uint64_t, uint64_t *);
bool ff_vkhws_image_count(uint64_t, uint64_t *);
bool ff_vkhws_transition_record(uint64_t, uint64_t, uint64_t);
bool ff_vkhws_transition(uint64_t, uint64_t, uint64_t *);
bool ff_vkhws_log_error(uint64_t, uint64_t);
bool ff_vkhws_families(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhws_acquire(uint64_t);
bool ff_vkhws_begin(uint64_t);
bool ff_vkhws_add_dependency(uint64_t, uint64_t *);
bool ff_vkhws_barrier(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhws_record_barrier(uint64_t);
bool ff_vkhws_submit(uint64_t, uint64_t *);
bool ff_vkhws_discard(uint64_t);
bool vive_vkhws_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
