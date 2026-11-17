/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SEGMENT_MUX_H
#define VIVE_SEGMENT_MUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_smx_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_smx_clock(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_smx_clock_value(uint64_t, uint64_t, uint64_t);
bool ff_vive_smx_close(uint64_t, uint64_t *);
bool ff_vive_smx_compare(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_smx_concat(uint64_t, uint64_t, uint64_t);
bool ff_vive_smx_counted(uint64_t);
bool ff_vive_smx_criteria(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_smx_end_time(uint64_t, uint64_t);
bool ff_vive_smx_entry_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_smx_extra(uint64_t);
bool ff_vive_smx_first(uint64_t, uint64_t);
bool ff_vive_smx_forced(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_smx_index(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_smx_last_duration(uint64_t, uint64_t);
bool ff_vive_smx_match(uint64_t, uint64_t, uint64_t *);
bool ff_vive_smx_no_match(uint64_t);
bool ff_vive_smx_open(uint64_t, uint64_t *);
bool ff_vive_smx_option_error(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_smx_parse_time(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_smx_put(uint64_t, const uint8_t *, size_t);
bool ff_vive_smx_real(uint64_t, uint64_t);
bool ff_vive_smx_save(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_smx_scale(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_smx_schedule(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_smx_start_entry(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_smx_timestamps(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_smx_trace(uint64_t, uint64_t);
bool ff_vive_smx_type(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_smx_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_segment_mux_list_entry(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_segment_mux_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_segment_mux_reference(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_segment_mux_schedule_list(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
