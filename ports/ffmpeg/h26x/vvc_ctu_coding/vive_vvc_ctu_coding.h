/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CTU_CODING_H
#define VIVE_VVC_CTU_CODING_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_ctu_coding_unit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_positions(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_vcu_act(uint64_t);
bool ff_vive_vcu_append(uint64_t, uint64_t);
bool ff_vive_vcu_available(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vcu_chroma(uint64_t);
bool ff_vive_vcu_chroma_qp(uint64_t);
bool ff_vive_vcu_claim(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vcu_coded(uint64_t, uint64_t *);
bool ff_vive_vcu_completed(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vcu_component(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcu_first(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcu_horizontal(uint64_t, uint64_t *);
bool ff_vive_vcu_ibc_bin(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcu_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vcu_inter(uint64_t, uint64_t *);
bool ff_vive_vcu_intra_mv(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcu_lfnst(uint64_t);
bool ff_vive_vcu_luma(uint64_t);
bool ff_vive_vcu_luma_qp(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcu_map(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcu_mode_bin(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcu_motion(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vcu_mts(uint64_t);
bool ff_vive_vcu_palette(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcu_palette_bin(uint64_t, uint64_t *);
bool ff_vive_vcu_position(uint64_t, uint64_t *);
bool ff_vive_vcu_prepare(uint64_t);
bool ff_vive_vcu_quad(uint64_t, uint64_t *);
bool ff_vive_vcu_sbt_bin(uint64_t, uint64_t *);
bool ff_vive_vcu_set_axis(uint64_t, uint64_t);
bool ff_vive_vcu_set_coded(uint64_t, uint64_t);
bool ff_vive_vcu_set_mode(uint64_t, uint64_t);
bool ff_vive_vcu_set_position(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcu_set_sbt(uint64_t, uint64_t);
bool ff_vive_vcu_set_skip(uint64_t, uint64_t);
bool ff_vive_vcu_skip(uint64_t, uint64_t *);
bool ff_vive_vcu_skipped(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcu_stamp(uint64_t, uint64_t);
bool ff_vive_vcu_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vcu_store_qp(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcu_transform(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcu_tu(uint64_t, uint64_t *, uint64_t *);
#endif
