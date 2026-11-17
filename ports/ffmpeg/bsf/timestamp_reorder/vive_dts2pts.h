/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DTS2PTS_H
#define VIVE_DTS2PTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_tr_reset(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_tr_receive(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_tr_unwrap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_d2p_log_queued(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_d2p_log_generated(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_d2p_log_output(uint64_t, uint64_t, uint64_t);
bool ff_vive_d2p_hevc_latency(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_d2p_insert(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_d2p_shift(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_d2p_find(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_d2p_node(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_d2p_remove(uint64_t, uint64_t);
bool ff_vive_d2p_enqueue(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_d2p_dequeue(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_d2p_bad_poc(uint64_t);
bool ff_vive_d2p_missing(uint64_t, uint64_t);
bool ff_vive_d2p_pts(uint64_t, uint64_t);
bool ff_vive_d2p_packet_times(uint64_t, uint64_t *, uint64_t *);

bool ff_vive_d2p_avc_slice(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_d2p_avc_structure(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                               uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_d2p_avc_order(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_d2p_avc_cycle(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_d2p_avc_offset(uint64_t, uint64_t, uint64_t *);
bool ff_vive_d2p_avc_marking(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_d2p_avc_operation(uint64_t, uint64_t, uint64_t *);
bool ff_vive_d2p_hevc_first(uint64_t, uint64_t, uint64_t *);
bool ff_vive_d2p_hevc_slice(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_d2p_hevc_limits(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_d2p_space(uint64_t, uint64_t *);
bool ff_vive_d2p_count(uint64_t, uint64_t *);
bool ff_vive_d2p_take(uint64_t, uint64_t *);
bool ff_vive_d2p_parse(uint64_t, uint64_t *);
bool ff_vive_d2p_unit_type(uint64_t, uint64_t, uint64_t *);
bool ff_vive_d2p_finish(uint64_t, uint64_t);
bool ff_vive_d2p_empty(uint64_t);
#endif
