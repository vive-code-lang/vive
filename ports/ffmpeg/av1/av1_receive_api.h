/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_RECEIVE_API_H
#define VIVE_AV1_RECEIVE_API_H
#include <stdint.h>
#include <stdbool.h>
bool vive_av1_receive(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1d_position(uint64_t job, uint64_t *cursor, uint64_t *count);
bool ff_vive_av1d_pull(uint64_t job, uint64_t *status);
bool ff_vive_av1d_split(uint64_t job, uint64_t *status, uint64_t *count);
bool ff_vive_av1d_begin(uint64_t job, uint64_t count);
bool ff_vive_av1d_packet_reset(uint64_t job);
bool ff_vive_av1d_unit(uint64_t job, uint64_t i, uint64_t *kind, uint64_t *content, uint64_t *sequence, uint64_t *header);
bool ff_vive_av1d_error(uint64_t job, uint64_t reason);
bool ff_vive_av1d_unknown(uint64_t job, uint64_t i);
bool ff_vive_av1d_save_sequence(uint64_t job, uint64_t i, uint64_t *status);
bool ff_vive_av1d_sequence_context(uint64_t job, uint64_t *status);
bool ff_vive_av1d_sequence_drop(uint64_t job);
bool ff_vive_av1d_sequence_ready(uint64_t job, uint64_t *params);
bool ff_vive_av1d_params(uint64_t job, uint64_t *status);
bool ff_vive_av1d_save_header(uint64_t job, uint64_t i, uint64_t kind, uint64_t *existing, uint64_t *index);
bool ff_vive_av1d_drop_header(uint64_t job);
bool ff_vive_av1d_use_existing(uint64_t job, uint64_t index);
bool ff_vive_av1d_current(uint64_t job, uint64_t *status);
bool ff_vive_av1d_layer(uint64_t job, uint64_t i);
bool ff_vive_av1d_frame_state(uint64_t job, uint64_t *present, uint64_t *accelerated);
bool ff_vive_av1d_start(uint64_t job, uint64_t i, uint64_t *status);
bool ff_vive_av1d_end(uint64_t job, uint64_t *status);
bool ff_vive_av1d_slice(uint64_t job, uint64_t i, uint64_t kind, uint64_t *status);
bool ff_vive_av1d_group(uint64_t job, uint64_t i, uint64_t kind, uint64_t *status, uint64_t *last, uint64_t *total);
bool ff_vive_av1d_show(uint64_t job, uint64_t *show);
bool ff_vive_av1d_flags(uint64_t job, uint64_t *flags);
bool ff_vive_av1d_refresh(uint64_t job, uint64_t slot);
bool ff_vive_av1d_output(uint64_t job, uint64_t *status);
bool ff_vive_av1d_output_ready(uint64_t job, uint64_t *ready);
bool ff_vive_av1d_cursor(uint64_t job, uint64_t i);
bool ff_vive_av1d_next_frame(uint64_t job, uint64_t i);
bool ff_vive_av1d_metadata_kind(uint64_t job, uint64_t i, uint64_t *tag);
bool ff_vive_av1d_cll(uint64_t job, uint64_t i);
bool ff_vive_av1d_mdcv(uint64_t job, uint64_t i);
bool ff_vive_av1d_t35(uint64_t job, uint64_t i, uint64_t *status);
#endif
