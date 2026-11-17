/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SVQ1_ENCODE_H
#define VIVE_SVQ1_ENCODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_svq1_encode_block(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, const uint8_t *p7, size_t n7, const uint8_t *p8, size_t n8, const uint8_t *p9, size_t n9, uint8_t *p10, size_t n10, uint8_t *p11, size_t n11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t *result);
bool vive_svq1_plane(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t *result);
bool vive_svq1_start(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_svq1_ident(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1);
bool vive_svq1_end(uint64_t x0, uint64_t x1);
bool vive_svq1_encode(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result);
#endif
bool ff_vive_svq1_begin_packet(uint64_t);
bool ff_vive_svq1_begin_writer(uint64_t, uint64_t);
bool ff_vive_svq1_bits_used(uint64_t, uint64_t *);
bool ff_vive_svq1_candidates(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_svq1_checkpoint(uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_clear_motion(uint64_t);
bool ff_vive_svq1_complete_packet(uint64_t, uint64_t);
bool ff_vive_svq1_complete_start(uint64_t, uint64_t *);
bool ff_vive_svq1_dimensions_error(uint64_t);
bool ff_vive_svq1_end_writer(uint64_t, uint64_t);
bool ff_vive_svq1_estimate(uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_finish_block(uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_free_base(uint64_t, uint64_t);
bool ff_vive_svq1_free_motion(uint64_t, uint64_t);
bool ff_vive_svq1_free_picture(uint64_t, uint64_t);
bool ff_vive_svq1_interpolate(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_me_finish(uint64_t);
bool ff_vive_svq1_me_init(uint64_t, uint64_t *);
bool ff_vive_svq1_me_row(uint64_t, uint64_t);
bool ff_vive_svq1_me_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_mode(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_motion(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_svq1_motion_bits(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq1_motion_buffers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq1_no_space(uint64_t);
bool ff_vive_svq1_packet_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq1_picture_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq1_pictures(uint64_t, uint64_t *);
bool ff_vive_svq1_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq1_plane_mb(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_plane_row(uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_put(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_put_field(uint64_t, uint64_t, uint64_t);
bool ff_vive_svq1_report(uint64_t);
bool ff_vive_svq1_scratch(uint64_t, uint64_t *);
bool ff_vive_svq1_select_picture(uint64_t, uint64_t);
bool ff_vive_svq1_skip(uint64_t);
bool ff_vive_svq1_space(uint64_t, uint64_t *);
bool ff_vive_svq1_square_error(uint64_t, uint64_t *);
bool ff_vive_svq1_vq(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq1_work_buffers(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
