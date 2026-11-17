/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VORBIS_DEC_PACKET_ABI_H
#define VORBIS_DEC_PACKET_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vdp_bits(uint64_t, uint64_t, uint64_t *);
bool vdp_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdp_select_mode(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vdp_zero(uint64_t, uint64_t);
bool vdp_plane(uint64_t, uint64_t, uint64_t *);
bool vdp_mux(uint64_t, uint64_t, uint64_t *);
bool vdp_floor_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdp_pair(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdp_residue_read(uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdp_inverse(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdp_buffers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vdp_multiply(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdp_transform(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdp_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdp_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdp_remember(uint64_t, uint64_t);
bool vive_vdp_audio(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint8_t *p9, size_t n9, uint8_t *p10, size_t n10, uint8_t *p11, size_t n11, uint64_t *result);
bool vdp_bitstream(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vdp_free(uint64_t);
bool vdp_ident(uint64_t, uint64_t *);
bool vdp_format(uint64_t, uint64_t *, uint64_t *);
bool vdp_uninit_layout(uint64_t);
bool vdp_unknown_layout(uint64_t, uint64_t);
bool vdp_known_layout(uint64_t, uint64_t);
bool vdp_rate(uint64_t, uint64_t);
bool vdp_setup(uint64_t, uint64_t *);
bool vdp_new_buffer(uint64_t, uint64_t, uint64_t *);
bool vdp_order(uint64_t, uint64_t, uint64_t *);
bool vdp_route(uint64_t, uint64_t, uint64_t);
bool vdp_parse(uint64_t, uint64_t *);
bool vdp_skip_samples(uint64_t, uint64_t);
bool vdp_publish(uint64_t, uint64_t);
bool vive_vdp_frame(uint64_t x0, uint64_t x1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result);
#endif
