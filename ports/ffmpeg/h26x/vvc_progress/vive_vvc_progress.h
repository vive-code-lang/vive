/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_PROGRESS_H
#define VIVE_VVC_PROGRESS_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vpg_frame_tracker(uint64_t, uint64_t *);
bool ff_vpg_allocate(uint64_t *);
bool ff_vpg_init_lock(uint64_t, uint64_t *);
bool ff_vpg_init_condition(uint64_t, uint64_t *);
bool ff_vpg_release(uint64_t);
bool ff_vpg_destroy_lock(uint64_t);
bool ff_vpg_destroy_condition(uint64_t);
bool ff_vpg_lock(uint64_t);
bool ff_vpg_unlock(uint64_t);
bool ff_vpg_signal(uint64_t);
bool ff_vpg_published(uint64_t, uint64_t, uint64_t *);
bool ff_vpg_publish(uint64_t, uint64_t, uint64_t);
bool ff_vpg_head_slot(uint64_t, uint64_t, uint64_t *);
bool ff_vpg_next_slot(uint64_t, uint64_t *);
bool ff_vpg_load_link(uint64_t, uint64_t *);
bool ff_vpg_store_link(uint64_t, uint64_t);
bool ff_vpg_listener_kind(uint64_t, uint64_t *);
bool ff_vpg_listener_row(uint64_t, uint64_t *);
bool ff_vpg_notify(uint64_t);
bool vive_vpg_past(uint64_t, uint64_t, uint64_t *);
bool vive_vpg_alloc(uint64_t *);
bool vive_vpg_free(uint64_t, uint64_t, uint64_t);
bool vive_vpg_add(uint64_t, uint64_t);
bool vive_vpg_report(uint64_t, uint64_t, uint64_t);
bool vive_vpg_finish(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
