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

/* Host projections used by the checked workers. */
bool ff_vive_pa_alloc(uint64_t, uint64_t *);
bool ff_vive_pa_buffer_adopt(uint64_t, uint64_t, uint64_t *);
bool ff_vive_pa_buffer_alloc(uint64_t, uint64_t *);
bool ff_vive_pa_buffer_new(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_pa_buffer_resize(uint64_t, uint64_t, uint64_t *);
bool ff_vive_pa_buffer_view(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_pa_byte_copy(uint64_t, uint64_t, uint64_t);
bool ff_vive_pa_call_copy(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_pa_clear(uint64_t);
bool ff_vive_pa_copy_properties(uint64_t, uint64_t);
bool ff_vive_pa_dict_next(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_pa_dict_set(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_pa_dispose(uint64_t);
bool ff_vive_pa_drop_buffer(uint64_t);
bool ff_vive_pa_drop_opaque(uint64_t);
bool ff_vive_pa_entry_new(uint64_t *);
bool ff_vive_pa_entry_parts(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_pa_error(uint64_t, uint64_t *);
bool ff_vive_pa_get_opaque(uint64_t, uint64_t, uint64_t *);
bool ff_vive_pa_head(uint64_t, uint64_t);
bool ff_vive_pa_init(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_pa_limits(uint64_t *, uint64_t *);
bool ff_vive_pa_link(uint64_t, uint64_t);
bool ff_vive_pa_list_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_pa_prft_info(uint64_t *, uint64_t *);
bool ff_vive_pa_prft_store(uint64_t, uint64_t, uint64_t);
bool ff_vive_pa_ref_buffer(uint64_t, uint64_t *);
bool ff_vive_pa_set_buffer(uint64_t, uint64_t);
bool ff_vive_pa_set_data(uint64_t, uint64_t);
bool ff_vive_pa_set_size(uint64_t, uint64_t);
bool ff_vive_pa_set_times(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_pa_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_pa_shell(uint64_t *);
bool ff_vive_pa_side_grow(uint64_t, uint64_t, uint64_t *);
bool ff_vive_pa_side_limit(uint64_t *);
bool ff_vive_pa_side_move(uint64_t, uint64_t, uint64_t);
bool ff_vive_pa_side_set_count(uint64_t, uint64_t);
bool ff_vive_pa_side_size(uint64_t, uint64_t);
bool ff_vive_pa_side_slots(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_pa_side_state(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_pa_side_view(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_pa_side_write(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_pa_store(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_pa_tail(uint64_t, uint64_t);
bool ff_vive_pa_take_ptr(uint64_t, uint64_t *);
bool ff_vive_pa_timebase(uint64_t, uint64_t, uint64_t *);
bool ff_vive_pa_timestamps(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_pa_transfer(uint64_t, uint64_t);
bool ff_vive_pa_writable(uint64_t, uint64_t *);
bool ff_vive_pa_zero(uint64_t, uint64_t);
#endif
