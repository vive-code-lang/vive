/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TEMPORAL_FRAMING_H
#define VIVE_TEMPORAL_FRAMING_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_temporal_av1_merge(uint64_t, uint64_t, uint64_t *);
bool vive_temporal_av1_split(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t *, uint64_t *, uint64_t *);
bool vive_temporal_evc_merge(uint64_t, uint64_t, uint64_t *);
bool vive_temporal_evc_nal(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_temporal_copy(const uint8_t *, size_t, uint8_t *, size_t);

bool ff_vive_av1m_receive(uint64_t job, uint64_t *state);
bool ff_vive_av1m_parse(uint64_t job, uint64_t *units);
bool ff_vive_av1m_type(uint64_t job, uint64_t slot, uint64_t *kind);
bool ff_vive_av1m_insert(uint64_t job, uint64_t slot);
bool ff_vive_av1m_emit(uint64_t job);
bool ff_vive_av1m_rotate(uint64_t job);
bool ff_vive_av1m_props(uint64_t job, uint64_t *buffered, uint64_t *incoming_pts, uint64_t *buffered_pts);
bool ff_vive_av1m_move_props(uint64_t job);
bool ff_vive_av1m_discard(uint64_t job);
bool ff_vive_av1m_reset(uint64_t job);
bool ff_vive_av1m_reject(uint64_t job, uint64_t reason);

bool ff_vive_av1s_receive(uint64_t job);
bool ff_vive_av1s_parse(uint64_t job, uint64_t *parsed);
bool ff_vive_av1s_count(uint64_t job, uint64_t *count);
bool ff_vive_av1s_unit(uint64_t job, uint64_t index, uint64_t *kind, uint64_t *length);
bool ff_vive_av1s_frame(uint64_t job, uint64_t index, uint64_t *existing,
                        uint64_t *shown, uint64_t *tiles);
bool ff_vive_av1s_tile(uint64_t job, uint64_t index, uint64_t *end);
bool ff_vive_av1s_slice(uint64_t job, uint64_t index, uint64_t length);
bool ff_vive_av1s_hide_pts(uint64_t job);
bool ff_vive_av1s_forward(uint64_t job);
bool ff_vive_av1s_release(uint64_t job);
bool ff_vive_av1s_warn(uint64_t job, uint64_t reason);

bool ff_vive_evc_available(uint64_t job, uint64_t *remaining, uint64_t *assembled);
bool ff_vive_evc_receive(uint64_t job, uint64_t *state);
bool ff_vive_evc_props(uint64_t job, uint64_t *buffered, uint64_t *incoming_pts, uint64_t *buffered_pts);
bool ff_vive_evc_retain(uint64_t job);
bool ff_vive_evc_read_nal(uint64_t job, uint64_t *error, uint64_t *length,
                          uint64_t *kind, uint64_t *tid);
bool ff_vive_evc_sps(uint64_t job);
bool ff_vive_evc_pps(uint64_t job);
bool ff_vive_evc_slice(uint64_t job, uint64_t kind, uint64_t tid, uint64_t *profile,
                       uint64_t *poc, uint64_t *previous);
bool ff_vive_evc_invalid(uint64_t job, uint64_t reason, uint64_t length);
bool ff_vive_evc_append(uint64_t job, uint64_t length);
bool ff_vive_evc_emit(uint64_t job);
#endif
