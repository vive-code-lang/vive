/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_HWOPEN_API_H
#define VIVE_VK_HWOPEN_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vkhwo_text(uint64_t, uint64_t *);
bool ff_vkhwo_decimal(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwo_index(uint64_t, uint64_t);
bool ff_vkhwo_name(uint64_t, uint64_t);
bool ff_vkhwo_instance(uint64_t, uint64_t *);
bool ff_vkhwo_select(uint64_t, uint64_t *);
bool ff_vkhwo_memory(uint64_t);
bool ff_vkhwo_extensions(uint64_t, uint64_t *);
bool ff_vkhwo_features(uint64_t, uint64_t);
bool ff_vkhwo_inspect_features(uint64_t);
bool ff_vkhwo_take_features(uint64_t);
bool ff_vkhwo_option(uint64_t, const uint8_t *, size_t, uint64_t *, uint64_t *);
bool ff_vkhwo_set_limit(uint64_t, uint64_t);
bool ff_vkhwo_set_linear(uint64_t, uint64_t);
bool ff_vkhwo_set_multiplane(uint64_t, uint64_t);
bool ff_vkhwo_set_avoid(uint64_t, uint64_t);
bool ff_vkhwo_nvidia(uint64_t, uint64_t *);
bool ff_vkhwo_queues(uint64_t, uint64_t *);
bool ff_vkhwo_create(uint64_t, uint64_t *);
bool ff_vkhwo_queue_count(uint64_t, uint64_t *);
bool ff_vkhwo_free_priority(uint64_t, uint64_t);
bool ff_vkhwo_free_queues(uint64_t);
bool ff_vkhwo_free_extensions(uint64_t);
bool ff_vkhwo_log_create(uint64_t, uint64_t);
bool ff_vkhwo_publish(uint64_t);
bool vive_vkhwo_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
