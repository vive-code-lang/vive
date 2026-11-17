/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SVQ3_STREAM_H
#define VIVE_SVQ3_STREAM_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_svq3_envelope(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
bool vive_svq3_unpack(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_svq3_slice_syntax(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4);
bool vive_svq3_slice_modes(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7);
bool vive_svq3_seqh(const uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1);
bool vive_svq3_sequence_size(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result0, uint64_t *result1);
bool vive_svq3_sequence_flags(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4, uint64_t *result5);
bool vive_svq3_watermark(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4, uint64_t *result5, uint64_t *result6, uint64_t *result7, uint64_t *result8);
bool vive_svq3_dequant(uint8_t *p0, size_t n0, uint64_t x1);
bool vive_svq3_mb_type_code(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result);
bool vive_svq3_start(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_svq3_row_layout(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_svq3_end(uint64_t x0);
bool vive_svq3_frame(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t *result);
bool vive_svq3_offsets(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3);
bool vive_svq3_references(uint8_t *p0, size_t n0, uint64_t x1);
bool vive_svq3_blank(uint8_t *p0, size_t n0, uint64_t x1);
#endif
bool ff_vive_svq3_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq3_bad_mb(uint64_t);
bool ff_vive_svq3_bad_number(uint64_t);
bool ff_vive_svq3_bad_tail(uint64_t, uint64_t);
bool ff_vive_svq3_band(uint64_t, uint64_t);
bool ff_vive_svq3_default_context(uint64_t);
bool ff_vive_svq3_dummy(uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq3_extra(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_svq3_finish_picture(uint64_t, uint64_t);
bool ff_vive_svq3_frame_slots(uint64_t);
bool ff_vive_svq3_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq3_got(uint64_t);
bool ff_vive_svq3_init_tables(uint64_t);
bool ff_vive_svq3_map_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq3_mb(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_svq3_mb_type(uint64_t, uint64_t *);
bool ff_vive_svq3_move_pending(uint64_t);
bool ff_vive_svq3_new_frame(uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq3_offsets(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq3_output(uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq3_packet_bits(uint64_t, uint64_t *);
bool ff_vive_svq3_picture_info(uint64_t);
bool ff_vive_svq3_picture_type(uint64_t, uint64_t);
bool ff_vive_svq3_position(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svq3_prepare_picture(uint64_t, uint64_t, uint64_t *);
bool ff_vive_svq3_previous(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_svq3_reconstruct(uint64_t);
bool ff_vive_svq3_ref_cache(uint64_t);
bool ff_vive_svq3_refs(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_svq3_release_buffer(uint64_t, uint64_t);
bool ff_vive_svq3_release_frame(uint64_t, uint64_t);
bool ff_vive_svq3_save_type(uint64_t, uint64_t);
bool ff_vive_svq3_slice(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_svq3_swap_references(uint64_t);
bool ff_vive_svq3_tail(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_svq3_type_warning(uint64_t);
bool ff_vive_svq3_used_bits(uint64_t, uint64_t *);
#endif
