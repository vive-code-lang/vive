/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SEEK_CONTROL_ABI_H
#define VIVE_SEEK_CONTROL_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_seek_control_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_seek_control_file(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_seek_control_flush(uint64_t, uint64_t *);
bool vive_seek_control_rescale_interval(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_sctl_caps(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sctl_stream_count(uint64_t, uint64_t *);
bool ff_vive_sctl_seek_any(uint64_t, uint64_t *);
bool ff_vive_sctl_errors(uint64_t *, uint64_t *);
bool ff_vive_sctl_default_stream(uint64_t, uint64_t *);
bool ff_vive_sctl_stream_at(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sctl_time_base(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sctl_read_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sctl_read_range(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sctl_binary_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sctl_queue_pictures(uint64_t, uint64_t *);
bool ff_vive_sctl_data_offset(uint64_t, uint64_t *);
bool ff_vive_sctl_io_size(uint64_t, uint64_t *);
bool ff_vive_sctl_io_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sctl_repositioned(uint64_t);
bool ff_vive_sctl_find_index(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sctl_index_count(uint64_t, uint64_t *);
bool ff_vive_sctl_index_entry(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sctl_entry_position(uint64_t, uint64_t *);
bool ff_vive_sctl_entry_time(uint64_t, uint64_t *);
bool ff_vive_sctl_update_dts(uint64_t, uint64_t, uint64_t);
bool ff_vive_sctl_packet(uint64_t, uint64_t *);
bool ff_vive_sctl_read_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sctl_packet_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sctl_unref_packet(uint64_t);
bool ff_vive_sctl_cd_graphics(uint64_t, uint64_t *);
bool ff_vive_sctl_missing_keys(uint64_t, uint64_t);
bool ff_vive_sctl_flush_packets(uint64_t);
bool ff_vive_sctl_get_parser(uint64_t, uint64_t *);
bool ff_vive_sctl_close_parser(uint64_t, uint64_t);
bool ff_vive_sctl_first_dts(uint64_t, uint64_t *);
bool ff_vive_sctl_reset_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sctl_set_delay(uint64_t, uint64_t, uint64_t);
bool ff_vive_sctl_skip_samples(uint64_t, uint64_t);
bool ff_vive_sctl_interval_load(uint64_t, uint64_t *);
bool ff_vive_sctl_interval_store(uint64_t, uint64_t);
#endif
