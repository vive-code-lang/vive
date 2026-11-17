/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_HWQUEUE_API_H
#define VIVE_VK_HWQUEUE_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vkhwq_row(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwq_mark(uint64_t, uint64_t, uint64_t);
bool ff_vkhwq_types(uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwq_operations(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwq_policy(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwq_selected(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwq_record(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhwq_count_families(uint64_t, uint64_t *);
bool ff_vkhwq_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwq_initialize(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhwq_fetch(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwq_log_empty(uint64_t);
bool ff_vkhwq_log_header(uint64_t);
bool ff_vkhwq_log_family(uint64_t, uint64_t, uint64_t);
bool ff_vkhwq_free(uint64_t);
bool ff_vkhwq_publish_count(uint64_t, uint64_t);
bool ff_vkhwq_set_infos(uint64_t, uint64_t, uint64_t);
bool ff_vkhwq_set_weight(uint64_t, uint64_t);
bool ff_vkhwq_set_info(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhwq_free_weights(uint64_t, uint64_t);
bool ff_vkhwq_legacy_reset(uint64_t, uint64_t *);
bool ff_vkhwq_legacy_assign(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkhwq_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
