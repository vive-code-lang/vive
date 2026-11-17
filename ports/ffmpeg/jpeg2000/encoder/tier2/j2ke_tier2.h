/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2KE_TIER2_H
#define VIVE_J2KE_TIER2_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_j2ke_block_at(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2ke_block_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2ke_copy_payload(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool ff_j2ke_emit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_j2ke_flush_info(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_j2ke_grid(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2ke_layer_info(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2ke_node_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2ke_outside(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_j2ke_precinct(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2ke_reset_trees(uint64_t);
bool ff_j2ke_set_block(uint64_t, uint64_t, uint64_t);
bool ff_j2ke_set_low(uint64_t, uint64_t, uint64_t);
bool ff_j2ke_set_value(uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2ke_packet(uint64_t, uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_j2ke_packets(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *result);
#endif
#endif
