/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_SEI_MESSAGES_H
#define VIVE_CBS_SEI_MESSAGES_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_seim_descriptor(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_seim_reserve(uint64_t, uint64_t);
bool ff_vive_seim_clear_rows(uint64_t, uint64_t, uint64_t);
bool ff_vive_seim_set_count(uint64_t, uint64_t);
bool ff_vive_seim_payload_unref(uint64_t, uint64_t);
bool ff_vive_seim_extension_unref(uint64_t, uint64_t);
bool ff_vive_seim_free_rows(uint64_t);
bool ff_vive_seim_unit(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_seim_list(uint64_t, uint64_t, uint64_t *);
bool ff_vive_seim_insert(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_seim_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_seim_remove(uint64_t, uint64_t);
bool ff_vive_seim_header(uint64_t, uint64_t, uint64_t);
bool ff_vive_seim_append(uint64_t, uint64_t *);
bool ff_vive_seim_retain(uint64_t);
bool ff_vive_seim_publish(uint64_t, uint64_t);
bool ff_vive_seim_message(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_seim_yield(uint64_t, uint64_t);
bool ff_vive_seim_compact(uint64_t, uint64_t, uint64_t);
bool vive_seim_lookup(uint64_t, uint64_t, uint64_t *);
bool vive_seim_payload_finalizer(uint64_t, uint64_t *);
bool vive_seim_append_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_seim_release_list(uint64_t, uint64_t);
bool vive_seim_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_seim_find(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_seim_delete(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
