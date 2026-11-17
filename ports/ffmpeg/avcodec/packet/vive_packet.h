/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVPACKET_H
#define VIVE_AVPACKET_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_packet_alloc(uint64_t *);
bool vive_packet_clone(uint64_t, uint64_t *);
bool vive_packet_copy_bytes(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_packet_defaults(uint64_t, uint64_t, uint64_t *);
bool vive_packet_fifo_transfer(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_packet_free(uint64_t, uint64_t *);
bool vive_packet_from_data(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_packet_grow(uint64_t, uint64_t, uint64_t *);
bool vive_packet_list_free(uint64_t, uint64_t *);
bool vive_packet_list_get(uint64_t, uint64_t, uint64_t *);
bool vive_packet_list_put(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_packet_move(uint64_t, uint64_t, uint64_t *);
bool vive_packet_name_index(uint64_t, uint64_t, uint64_t *);
bool vive_packet_new(uint64_t, uint64_t, uint64_t *);
bool vive_packet_own(uint64_t, uint64_t, uint64_t *);
bool vive_packet_pack(uint64_t, uint64_t *, uint64_t *);
bool vive_packet_prft(uint64_t, uint64_t, uint64_t *);
bool vive_packet_properties(uint64_t, uint64_t, uint64_t *);
bool vive_packet_ref(uint64_t, uint64_t, uint64_t *);
bool vive_packet_rescale(uint64_t, uint64_t, uint64_t *);
bool vive_packet_shrink(uint64_t, uint64_t, uint64_t *);
bool vive_packet_side_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_packet_side_free(uint64_t, uint64_t, uint64_t *);
bool vive_packet_side_lookup(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_packet_side_new(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_packet_side_remove(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_packet_side_shrink(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_packet_unpack(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_packet_unref(uint64_t, uint64_t *);
bool vive_packet_zero_bytes(uint8_t *, size_t, uint64_t *);
#endif
