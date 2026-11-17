/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DERIVED_SPS_H
#define VIVE_VVC_DERIVED_SPS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_sps_qp(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t *result);
bool vive_vvc_sps_decode(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool ff_vive_vss_colours(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vss_count(uint64_t, uint64_t);
bool ff_vive_vss_delta(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vss_depth(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vss_descriptor(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vss_discard(uint64_t);
bool ff_vive_vss_equal(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vss_format(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vss_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vss_gpm(uint64_t, uint64_t);
bool ff_vive_vss_history(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vss_install(uint64_t, uint64_t);
bool ff_vive_vss_intervals(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vss_known_colours(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vss_mark(uint64_t, uint64_t);
bool ff_vive_vss_new(uint64_t, uint64_t *);
bool ff_vive_vss_qp(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vss_reset(uint64_t, uint64_t);
bool ff_vive_vss_sampling(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vss_set_colours(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vss_set_depth(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vss_set_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vss_set_reorder(uint64_t, uint64_t);
bool ff_vive_vss_set_sar(uint64_t, uint64_t, uint64_t);
bool ff_vive_vss_stream(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vss_unknown_sar(uint64_t, uint64_t);
bool ff_vive_vss_unsupported(uint64_t);
bool ff_vive_vss_value(uint64_t, uint64_t, uint64_t);
bool ff_vive_vss_vui(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
