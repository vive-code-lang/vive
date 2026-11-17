/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2KP_H
#define VIVE_J2KP_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include "j2kp_segment_exports.h"
#include "j2kp_orders_exports.h"
bool ff_j2kp_node_get(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2kp_node_set(uint64_t, uint64_t, uint64_t);
bool ff_j2kp_combine(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2kp_set_layer(uint64_t, uint64_t);
bool ff_j2kp_load_stream(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_j2kp_report(uint64_t, uint64_t, uint64_t);
bool ff_j2kp_peek_marker(uint64_t, uint64_t *, uint64_t *);
bool ff_j2kp_advance(uint64_t, uint64_t);
bool ff_j2kp_bit(uint64_t, uint64_t *);
bool ff_j2kp_band(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2kp_block(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_j2kp_init_block(uint64_t, uint64_t, uint64_t);
bool ff_j2kp_read_tree(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_j2kp_include_block(uint64_t, uint64_t, uint64_t);
bool ff_j2kp_block_segments(uint64_t, uint64_t, uint64_t *);
bool ff_j2kp_flush(uint64_t);
bool ff_j2kp_store_stream(uint64_t, uint64_t, uint64_t);
bool ff_j2kp_block_payload(uint64_t, uint64_t, uint64_t *);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2kp_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_j2kp_bits(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_j2kp_align(const uint8_t *, size_t, uint64_t *);
bool vive_j2kp_passes(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_j2kp_lblock(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_j2kp_tree(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t *, uint64_t *, uint64_t *);
bool vive_j2kp_parse(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
