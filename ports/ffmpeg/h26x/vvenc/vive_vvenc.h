/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVENC_H
#define VIVE_VVENC_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vvenc_init(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_vvenc_verbosity(uint64_t x0, uint64_t *result);
bool vive_vvenc_frame(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_vvenc_close(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_vvenc_log(uint64_t x0, uint64_t x1, uint64_t x2);
bool vive_vvenc_payload(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1);

bool ff_vive_vve_adapt(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vve_allocate_au(uint64_t, uint64_t *);
bool ff_vive_vve_allocate_payload(uint64_t, uint64_t *);
bool ff_vive_vve_close(uint64_t, uint64_t *);
bool ff_vive_vve_close_au(uint64_t);
bool ff_vive_vve_color_input(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vve_context(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vve_copy_extra(uint64_t, uint64_t);
bool ff_vive_vve_copy_packet(uint64_t, uint64_t);
bool ff_vive_vve_create(uint64_t, uint64_t *);
bool ff_vive_vve_defaults(uint64_t, uint64_t);
bool ff_vive_vve_dts(uint64_t);
bool ff_vive_vve_emit(uint64_t, uint64_t);
bool ff_vive_vve_encode(uint64_t, uint64_t *);
bool ff_vive_vve_extra(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vve_hdr(uint64_t, uint64_t);
bool ff_vive_vve_headers(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vve_idr(uint64_t);
bool ff_vive_vve_init_pass(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vve_intra_gop(uint64_t);
bool ff_vive_vve_level(uint64_t, uint64_t);
bool ff_vive_vve_level_string(uint64_t, uint64_t *);
bool ff_vive_vve_library_verbosity(uint64_t, uint64_t *);
bool ff_vive_vve_log_error(uint64_t, uint64_t, uint64_t);
bool ff_vive_vve_log_level(uint64_t, uint64_t *);
bool ff_vive_vve_matrix(uint64_t, uint64_t);
bool ff_vive_vve_next_option(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vve_open(uint64_t, uint64_t *);
bool ff_vive_vve_option(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vve_output_log(uint64_t, uint64_t);
bool ff_vive_vve_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vve_packet_options(uint64_t);
bool ff_vive_vve_pass(uint64_t, uint64_t);
bool ff_vive_vve_passes(uint64_t, uint64_t);
bool ff_vive_vve_peak(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vve_pitch(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vve_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vve_pri(uint64_t, uint64_t);
bool ff_vive_vve_pts(uint64_t);
bool ff_vive_vve_refresh(uint64_t);
bool ff_vive_vve_report(uint64_t);
bool ff_vive_vve_result(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vve_start(uint64_t);
bool ff_vive_vve_threads(uint64_t, uint64_t);
bool ff_vive_vve_timebase(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vve_timestamp(uint64_t, uint64_t);
bool ff_vive_vve_timing(uint64_t, uint64_t, uint64_t);
bool ff_vive_vve_transfer(uint64_t, uint64_t);
bool ff_vive_vve_verbosity(uint64_t, uint64_t);
bool ff_vive_vve_vui(uint64_t);
bool ff_vive_vve_yuv(uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
