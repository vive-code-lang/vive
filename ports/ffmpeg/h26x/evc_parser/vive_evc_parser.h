/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EVC_PARSER_H
#define VIVE_EVC_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_evc_parser_frame(const uint8_t *data, size_t data_size, const uint8_t *extra, size_t extra_capacity,
                           uint64_t job, uint64_t n, uint64_t extra_size, uint64_t *keep);
bool vive_evc_parser_depth(uint64_t bits, uint64_t *row);
bool vive_evc_parser_close(uint64_t job);
bool ff_vive_evcp_begin(uint64_t job, uint64_t *read_extra);
bool ff_vive_evcp_mark_extra(uint64_t job);
bool ff_vive_evcp_bits(uint64_t job, uint64_t input, uint64_t offset, uint64_t n, uint64_t *status);
bool ff_vive_evcp_sps(uint64_t job, uint64_t *status);
bool ff_vive_evcp_pps(uint64_t job, uint64_t *status);
bool ff_vive_evcp_slice(uint64_t job, uint64_t kind, uint64_t *status);
bool ff_vive_evcp_geometry(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *crop, uint64_t *l,
                           uint64_t *r, uint64_t *t, uint64_t *b);
bool ff_vive_evcp_set_geometry(uint64_t job, uint64_t cw, uint64_t ch, uint64_t w, uint64_t h);
bool ff_vive_evcp_picture(uint64_t job, uint64_t *type, uint64_t *profile, uint64_t *depth, uint64_t *chroma);
bool ff_vive_evcp_set_picture(uint64_t job, uint64_t type, uint64_t profile, uint64_t format, uint64_t chroma, uint64_t key);
bool ff_vive_evcp_timing(uint64_t job, uint64_t *vui, uint64_t *present, uint64_t *ticks, uint64_t *scale);
bool ff_vive_evcp_clear_rate(uint64_t job);
bool ff_vive_evcp_reduce_rate(uint64_t job, uint64_t ticks, uint64_t scale);
bool ff_vive_evcp_poc(uint64_t job, uint64_t kind, uint64_t tid, uint64_t *status, uint64_t *number);
bool ff_vive_evcp_set_number(uint64_t job, uint64_t number);
bool ff_vive_evcp_report(uint64_t job, uint64_t msg, uint64_t detail);
bool ff_vive_evcp_release(uint64_t job);
#endif
