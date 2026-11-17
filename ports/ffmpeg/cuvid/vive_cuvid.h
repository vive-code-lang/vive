/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CUVID_H
#define VIVE_CUVID_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_cuvid_probe(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cuvid_format(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *);
bool vive_cuvid_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *);
bool vive_cuvid_pool(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                     uint64_t *);
bool vive_cuvid_capability(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cuvid_queue_full(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cuvid_config_payload(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                               uint64_t *, uint64_t *);
bool vive_cuvid_key(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cuvid_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_cuvid_sdk_format(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_cuvid_signal(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_cuvid_dimensions(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_cuvid_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cuvid_flush_session(uint64_t, uint64_t *);
bool vive_cuvid_close(uint64_t);
bool vive_cuvid_frame_flags(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t *);
bool vive_cuvid_field_pts(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *);
bool vive_cuvid_receive(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cuvid_send(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *);
bool vive_cuvid_display(uint64_t, uint64_t, uint64_t);
bool vive_cuvid_sequence(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cuvid_capability_error(uint64_t, uint64_t, uint64_t);
bool ff_vive_cuvid_supported_depth(uint64_t, uint64_t, uint64_t);
bool ff_vive_cuvid_query_depth(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cuvid_capability_log(uint64_t);
bool ff_vive_cuvid_probe_format(uint64_t, uint64_t *);
bool ff_vive_cuvid_option(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_load(uint64_t, uint64_t *);
bool ff_vive_cuvid_alloc_queue(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_bind_frames(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_bind_device(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_parser_parameters(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_private_data(uint64_t, uint64_t *);
bool ff_vive_cuvid_context(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_probe_device(uint64_t, uint64_t *);
bool ff_vive_cuvid_create_parser(uint64_t, uint64_t *);
bool ff_vive_cuvid_parse_header(uint64_t, uint64_t *);
bool ff_vive_cuvid_start_clock(uint64_t, uint64_t);
bool ff_vive_cuvid_shutdown(uint64_t);
bool ff_vive_cuvid_discard_frames(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cuvid_drop_handle(uint64_t, uint64_t);
bool ff_vive_cuvid_free_queue(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cuvid_close_context(uint64_t, uint64_t);
bool ff_vive_cuvid_close_handle(uint64_t, uint64_t);
bool ff_vive_cuvid_release_refs(uint64_t);
bool ff_vive_cuvid_drain(uint64_t, uint64_t *);
bool ff_vive_cuvid_full(uint64_t, uint64_t *);
bool ff_vive_cuvid_get_packet(uint64_t, uint64_t *);
bool ff_vive_cuvid_send_received(uint64_t, uint64_t *);
bool ff_vive_cuvid_get_display(uint64_t, uint64_t *);
bool ff_vive_cuvid_map_picture(uint64_t, uint64_t *);
bool ff_vive_cuvid_frame_kind(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cuvid_device_buffer(uint64_t, uint64_t *);
bool ff_vive_cuvid_frame_props(uint64_t, uint64_t *);
bool ff_vive_cuvid_software_view(uint64_t, uint64_t *);
bool ff_vive_cuvid_destination_pitch(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_copy_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_set_plane(uint64_t, uint64_t, uint64_t);
bool ff_vive_cuvid_transfer(uint64_t, uint64_t *);
bool ff_vive_cuvid_properties(uint64_t);
bool ff_vive_cuvid_finish_picture(uint64_t, uint64_t);
bool ff_vive_cuvid_mark_flush(uint64_t);
bool ff_vive_cuvid_parse(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_callback_error(uint64_t, uint64_t *);
bool ff_vive_cuvid_queue_field(uint64_t, uint64_t, uint64_t);
bool ff_vive_cuvid_incoming(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cuvid_sequence_error(uint64_t, uint64_t);
bool ff_vive_cuvid_negotiate(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cuvid_refresh_frames(uint64_t, uint64_t *);
bool ff_vive_cuvid_describe(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cuvid_destroy_decoder(uint64_t, uint64_t *);
bool ff_vive_cuvid_frame_pool(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cuvid_output_format(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cuvid_queue_sizes(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cuvid_reserve(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cuvid_create_decoder(uint64_t, uint64_t *);
bool ff_vive_cuvid_initialize_frames(uint64_t, uint64_t *);
bool ff_vive_cuvid_decode_surfaces(uint64_t, uint64_t);
#endif
