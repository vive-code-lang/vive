/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_X264_H
#define VIVE_X264_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_x264_avcc(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t *result);
bool vive_x264_close(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_x264_copy(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1);
bool vive_x264_encoded(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result);
bool vive_x264_extradata(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_x264_flush(uint64_t x0);
bool vive_x264_lookup(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_x264_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_x264_sse(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);

bool ff_vx_extra_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vx_extra_copy(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vx_extra_finish(uint64_t, uint64_t);
bool ff_vx_headers(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vx_nal(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vx_packet_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vx_packet_copy(uint64_t, uint64_t, uint64_t);
bool ff_vx_sei_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vx_sei_copy(uint64_t, uint64_t, uint64_t);
bool ff_vx_sei_note(uint64_t, uint64_t);
bool ff_vx_sei_size(uint64_t, uint64_t);
bool ff_vx_write_avcc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vxo_clean_params(uint64_t);
bool ff_vxo_clear_opaque(uint64_t, uint64_t);
bool ff_vxo_close(uint64_t);
bool ff_vxo_delayed(uint64_t, uint64_t *);
bool ff_vxo_duration(uint64_t, uint64_t *);
bool ff_vxo_encode(uint64_t, uint64_t *, uint64_t *);
bool ff_vxo_free_opaque(uint64_t);
bool ff_vxo_free_sei(uint64_t);
bool ff_vxo_got(uint64_t, uint64_t);
bool ff_vxo_key(uint64_t);
bool ff_vxo_opaque_count(uint64_t, uint64_t *);
bool ff_vxo_open(uint64_t, uint64_t *);
bool ff_vxo_packed(uint64_t, uint64_t *);
bool ff_vxo_prepare(uint64_t, uint64_t *);
bool ff_vxo_prft(uint64_t, uint64_t);
bool ff_vxo_recon_clear(uint64_t);
bool ff_vxo_recon_format(uint64_t, uint64_t *, uint64_t *);
bool ff_vxo_recon_plane(uint64_t, uint64_t);
bool ff_vxo_recon_shape(uint64_t);
bool ff_vxo_recon_writable(uint64_t, uint64_t *);
bool ff_vxo_release(uint64_t);
bool ff_vxo_saved_size(uint64_t, uint64_t *);
bool ff_vxo_set_saved_size(uint64_t, uint64_t);
bool ff_vxo_stamp(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vxo_stats(uint64_t, uint64_t, uint64_t);
bool ff_vxo_stats_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vxo_stats_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vxo_transfer(uint64_t);
bool ff_vxo_type(uint64_t, uint64_t *);
bool ff_vxo_warning(uint64_t, uint64_t);
#endif
