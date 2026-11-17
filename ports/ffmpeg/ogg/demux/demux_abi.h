/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_DEMUX_ABI_H
#define VIVE_OGG_DEMUX_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_ogg_assembly_page(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_assembly_track(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_assembly_identify(uint64_t, uint64_t *);
bool ff_vive_ogg_assembly_unknown(uint64_t);
bool ff_vive_ogg_assembly_window(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_assembly_carry(uint64_t, uint64_t);
bool vive_ogg_assembly_piece(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_assembly_scan(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_body_window(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_body_resize(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_body_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_body_allocate(uint64_t, uint64_t *);
bool ff_vive_ogg_body_release(uint64_t);
bool ff_vive_ogg_body_input(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_body_checksum(uint64_t, uint64_t *);
bool ff_vive_ogg_body_issue(uint64_t, uint64_t);
bool ff_vive_ogg_body_retry(uint64_t);
bool ff_vive_ogg_body_tracks(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_body_admit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_body_failed(uint64_t);
bool ff_vive_ogg_body_transfer(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ogg_body_copy(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_ogg_body_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_clock_take(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_clock_granule(uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_clock_key(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_close_window(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_close_codec(uint64_t, uint64_t);
bool ff_vive_ogg_close_fields(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_close_release(uint64_t);
bool ff_vive_ogg_close_count(uint64_t, uint64_t *);
bool ff_vive_ogg_close_table(uint64_t, uint64_t *);
bool vive_ogg_close_stream(uint64_t context, uint64_t index);
bool vive_ogg_close_tracks(uint64_t context);
bool ff_vive_ogg_header_begin(uint64_t);
bool ff_vive_ogg_header_packet(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_header_found(uint64_t, uint64_t *);
bool ff_vive_ogg_header_fields(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_header_take(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_header_free(uint64_t);
bool ff_vive_ogg_header_warning(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_header_stamp(uint64_t, uint64_t, uint64_t);
bool ff_vive_ogg_header_length(uint64_t, uint64_t *);
bool vive_ogg_header_read(uint64_t, uint64_t *);
bool vive_ogg_capture_chunk(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_probe_header(const uint8_t *, size_t, uint64_t *);
bool vive_ogg_page_fields(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_length_size(uint64_t, uint64_t *);
bool ff_vive_ogg_length_save(uint64_t, uint64_t *);
bool ff_vive_ogg_length_restore(uint64_t);
bool ff_vive_ogg_length_tail(uint64_t, uint64_t);
bool ff_vive_ogg_length_read_page(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_length_track(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_length_convert(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_length_write(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ogg_length_rewind(uint64_t);
bool ff_vive_ogg_length_read_packet(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_length_stamp(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_duration_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_page_install(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_packet_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_packet_payload(uint64_t, uint64_t *);
bool ff_vive_ogg_packet_skip(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_packet_reset_clock(uint64_t);
bool ff_vive_ogg_packet_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_packet_clear(uint64_t, uint64_t);
bool vive_ogg_packet_payload(const uint8_t *, size_t, uint64_t, uint64_t, uint8_t *, size_t);
bool vive_ogg_packet_skip_data(uint64_t, uint64_t, uint8_t *, size_t);
bool ff_vive_ogg_reset_position(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_reset_slot(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_reset_free(uint64_t);
bool ff_vive_ogg_reset_finish(uint64_t, uint64_t);
bool vive_ogg_reset_streams(uint64_t);
bool ff_vive_ogg_seek_reset(uint64_t);
bool ff_vive_ogg_seek_video(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_seek_key(uint64_t, uint64_t, uint64_t);
bool ff_vive_ogg_seek_binary(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_seek_run(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_snapshot_take(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_snapshot_clear(uint64_t, uint64_t, uint64_t);
bool ff_vive_ogg_snapshot_install(uint64_t, uint64_t, uint64_t);
bool ff_vive_ogg_save_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_save_window(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_save_install(uint64_t, uint64_t, uint64_t);
bool ff_vive_ogg_save_attach(uint64_t, uint64_t);
bool ff_vive_ogg_save_rollback(uint64_t);
bool vive_ogg_snapshot_discard(uint64_t, uint64_t *);
bool vive_ogg_snapshot_restore(uint64_t);
bool vive_ogg_snapshot_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_ogg_snapshot_save(uint64_t, uint64_t *);
bool ff_vive_ogg_codec_word(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_codec_lookup(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_stream_scan(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ogg_stream_replace(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                             uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_tail_granule(uint64_t, uint64_t *);
bool ff_vive_ogg_tail_missing(uint64_t);
bool ff_vive_ogg_tail_begin(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_tail_prepare(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_tail_codec(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_tail_error(uint64_t, uint64_t);
bool ff_vive_ogg_tail_range(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_tail_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ogg_tail_advance(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ogg_tail_laces(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_tail_mark(uint64_t, uint64_t, uint64_t);
bool vive_ogg_tail_run(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_timestamp_move(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_timestamp_reset(uint64_t);
bool ff_vive_ogg_timestamp_tell(uint64_t, uint64_t *);
bool ff_vive_ogg_timestamp_packet(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_timestamp_page(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_timestamp_clock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_timestamp_store(uint64_t, uint64_t);
bool vive_ogg_timestamp_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_track_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_track_blocked(uint64_t);
bool ff_vive_ogg_track_table(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_track_window(uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_track_stream(uint64_t, uint64_t *);
bool ff_vive_ogg_track_release(uint64_t);
bool ff_vive_ogg_track_clock(uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_track_publish(uint64_t, uint64_t);
bool vive_ogg_track_create(uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_step_header(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_step_offset_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_step_position(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_step_restore(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ogg_step_advance(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ogg_wire_read(uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_wire_checksum(uint64_t, uint64_t);
bool ff_vive_ogg_wire_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_wire_position(uint64_t, uint64_t *);
bool ff_vive_ogg_wire_fixed(uint64_t);
bool ff_vive_ogg_wire_finish(uint64_t, uint64_t *);
bool ff_vive_ogg_wire_stored(uint64_t, uint64_t *);
bool ff_vive_ogg_wire_count(uint64_t, uint64_t *);
bool ff_vive_ogg_wire_segments(uint64_t, uint64_t, uint64_t *);
bool vive_ogg_demux_lace_table(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_capture_begin(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ogg_capture_seek(uint64_t, uint64_t);
bool ff_vive_ogg_capture_buffer(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_capture_octet(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_capture_missing(uint64_t);
bool vive_ogg_capture_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ogg_delivery_repositioned(uint64_t, uint64_t *);
bool ff_vive_ogg_delivery_reset(uint64_t);
bool ff_vive_ogg_delivery_next(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ogg_delivery_properties(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                                     uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                                     uint64_t *, uint64_t *);
bool vive_ogg_deliver_packet(uint64_t, uint64_t, uint64_t *);
#endif
