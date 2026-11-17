/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_PARSER_H
#define VIVE_VVC_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_vvcp_append(uint64_t);
bool ff_vive_vvcp_boundary(uint64_t, uint64_t *);
bool ff_vive_vvcp_clear_size(uint64_t);
bool ff_vive_vvcp_close(uint64_t);
bool ff_vive_vvcp_combine(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vvcp_embedded(uint64_t);
bool ff_vive_vvcp_extradata(uint64_t, uint64_t *);
bool ff_vive_vvcp_free_fragment(uint64_t);
bool ff_vive_vvcp_free_pending(uint64_t);
bool ff_vive_vvcp_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vvcp_has_header(uint64_t, uint64_t *);
bool ff_vive_vvcp_header_kind(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcp_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_vvcp_log_context(uint64_t, uint64_t);
bool ff_vive_vvcp_metadata(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vvcp_move(uint64_t);
bool ff_vive_vvcp_open(uint64_t, uint64_t *);
bool ff_vive_vvcp_order_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vvcp_output(uint64_t, uint64_t);
bool ff_vive_vvcp_packet_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcp_ph(uint64_t, uint64_t);
bool ff_vive_vvcp_pps(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vvcp_previous(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vvcp_rate(uint64_t, uint64_t, uint64_t);
bool ff_vive_vvcp_read(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vvcp_release(uint64_t, uint64_t);
bool ff_vive_vvcp_reset(uint64_t);
bool ff_vive_vvcp_select(uint64_t);
bool ff_vive_vvcp_slice(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcp_sps(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vvcp_store_order(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vvcp_style(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcp_timing(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vvcp_unit_kind(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvcp_use_last(uint64_t);

bool vive_vvc_frame_end(const uint8_t *src, size_t size, uint64_t history, uint64_t active,
                        uint64_t *window, uint64_t *started, uint64_t *offset);
bool vive_vvc_parser_open(uint64_t job, uint64_t *status);
bool vive_vvc_parser_close(uint64_t job);
bool vive_vvc_parser(uint64_t job, uint64_t size, uint64_t extra, uint64_t parsed,
                     uint64_t complete, uint64_t invalid, uint64_t oom, uint64_t *consumed);
#endif
