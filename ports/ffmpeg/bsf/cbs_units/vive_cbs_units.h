/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_UNITS_H
#define VIVE_CBS_UNITS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_cbs_units_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_cbs_units_packet(uint64_t, uint64_t, uint64_t);
bool vive_cbs_trace_init(uint64_t, uint64_t);
bool vive_cbs_trace_fields(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cbs_trace_packet(uint64_t);
bool vive_cbs_pps_init(uint64_t, uint64_t);
bool vive_cbs_pps_packet(uint64_t);

bool ff_vive_cbs_open_input(uint64_t);
bool ff_vive_cbs_open_output(uint64_t);
bool ff_vive_cbs_receive(uint64_t);
bool ff_vive_cbs_read_extra(uint64_t);
bool ff_vive_cbs_read_side(uint64_t);
bool ff_vive_cbs_read_packet(uint64_t);
bool ff_vive_cbs_write_extra(uint64_t);
bool ff_vive_cbs_write_packet(uint64_t);
bool ff_vive_cbs_has_side(uint64_t, uint64_t *);
bool ff_vive_cbs_unit_count(uint64_t, uint64_t *);
bool ff_vive_cbs_unit_type(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_reset(uint64_t);
bool ff_vive_cbs_unref(uint64_t);
bool ff_vive_cbs_notice(uint64_t, uint64_t);
bool ff_vive_cbs_option_char(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_option_number(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cbs_allocate_types(uint64_t, uint64_t);
bool ff_vive_cbs_put_type(uint64_t, uint64_t, uint64_t);
bool ff_vive_cbs_get_type(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cbs_raw_units(uint64_t);
bool ff_vive_cbs_discard_frames(uint64_t);
bool ff_vive_cbs_delete_unit(uint64_t, uint64_t);
bool ff_vive_cbs_retry(uint64_t);
bool ff_vive_cbs_enable_trace(uint64_t);
bool ff_vive_cbs_timestamps(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cbs_log_packet(uint64_t, uint64_t);
bool ff_vive_cbs_writable_unit(uint64_t, uint64_t);
bool ff_vive_cbs_set_pps(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cbs_slice_qp(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cbs_set_slice_qp(uint64_t, uint64_t, uint64_t);
bool ff_vive_cbs_write_fragment(uint64_t);
bool ff_vive_cbs_replace_side(uint64_t);
bool ff_vive_cbs_invalid_data(uint64_t);
#endif
