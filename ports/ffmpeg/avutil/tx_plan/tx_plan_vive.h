/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_TX_PLAN_H
#define VIVE_FFMPEG_TX_PLAN_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
bool vive_tx_plan_request(uint64_t family, uint64_t length, uint64_t flags, uint64_t present,
                          uint64_t *normalized, uint64_t *scale);
bool vive_tx_plan_required(uint64_t flags, uint64_t *required);
bool vive_tx_plan_candidate(const uint8_t *factors, size_t size, uint64_t big, uint64_t mode,
                            uint64_t family, uint64_t candidate_family, uint64_t backward,
                            uint64_t required_flags, uint64_t flags, uint64_t cpu, uint64_t hardware,
                            uint64_t base, uint64_t length, uint64_t minimum, uint64_t maximum,
                            uint64_t required_factors, uint64_t *accepted, uint64_t *priority,
                            uint64_t *product, uint64_t *leftover);
bool vive_tx_plan_order(uint8_t *, size_t, uint64_t count, uint64_t stride, uint64_t field, uint64_t big);
bool vive_tx_context_reset(uint64_t node, uint64_t free_children, uint64_t stride, uint64_t slots);
bool vive_tx_identity_supported(uint64_t type, uint64_t *accepted);
bool vive_tx_identity_copy(const uint8_t *, size_t, uint8_t *, size_t);
bool ff_vive_tx_child_array(uint64_t node, uint64_t *base);
bool ff_vive_tx_uninitialize(uint64_t node);
bool ff_vive_tx_release_storage(uint64_t node, uint64_t free_children);
bool vive_tx_plan_execute(uint64_t frame, uint64_t direction, uint64_t opts, uint64_t count,
                          uint64_t unavailable, uint64_t no_memory, uint64_t big, uint64_t *status);
bool ff_vive_tx_candidates(uint64_t, uint64_t *);
bool ff_vive_tx_reserve_children(uint64_t, uint64_t *);
bool ff_vive_tx_initialize(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tx_reject(uint64_t);
bool ff_vive_tx_append(uint64_t);
bool ff_vive_tx_discard_empty(uint64_t);
bool ff_vive_tx_new_map(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tx_copy_map(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tx_free_map(uint64_t);
bool ff_vive_tx_fill_indices(uint64_t, uint64_t, uint64_t);
bool ff_vive_tx_invert_indices(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_map_identity_or_reverse(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_map_invert(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_tx_plan_collect(uint64_t frame, uint64_t groups, uint64_t type, uint64_t length,
                          uint64_t inverse, uint64_t flags, uint64_t cpu, uint64_t *added, uint64_t *complete);
bool vive_tx_plan_decompose(uint8_t *candidates, size_t bytes, uint8_t *dst, size_t size,
                            uint64_t groups, uint64_t type, uint64_t length, uint64_t inverse,
                            uint64_t cpu, uint64_t big, uint64_t *added);
bool ff_vive_tx_catalog_entry(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tx_catalog_match(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tx_append_match(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
