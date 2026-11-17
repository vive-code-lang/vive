/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CTU_TRANSFORM_H
#define VIVE_VVC_CTU_TRANSFORM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_ctu_add_tb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_add_tu(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_chroma_offsets(uint64_t, uint64_t, uint64_t);
bool vive_vvc_ctu_isp_parts(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_transform(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_vctt_alloc(uint64_t, uint64_t *);
bool ff_vive_vctt_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vctt_block_state(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vctt_cb(uint64_t, uint64_t *);
bool ff_vive_vctt_cbf(uint64_t, uint64_t, uint64_t);
bool ff_vive_vctt_clear(uint64_t, uint64_t);
bool ff_vive_vctt_clear_offsets(uint64_t);
bool ff_vive_vctt_coeffs(uint64_t, uint64_t);
bool ff_vive_vctt_count(uint64_t, uint64_t *);
bool ff_vive_vctt_cr(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vctt_cu_pos(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vctt_get_infer(uint64_t, uint64_t *);
bool ff_vive_vctt_head(uint64_t, uint64_t);
bool ff_vive_vctt_infer(uint64_t, uint64_t);
bool ff_vive_vctt_joint(uint64_t, uint64_t);
bool ff_vive_vctt_next(uint64_t, uint64_t);
bool ff_vive_vctt_offset(uint64_t, uint64_t *);
bool ff_vive_vctt_offset_index(uint64_t, uint64_t *);
bool ff_vive_vctt_pick_offsets(uint64_t, uint64_t);
bool ff_vive_vctt_qp_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vctt_qp_y(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vctt_read_joint(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vctt_read_ts(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vctt_residual(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vctt_sbt(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vctt_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vctt_size(uint64_t, uint64_t);
bool ff_vive_vctt_store_cbf(uint64_t, uint64_t, uint64_t);
bool ff_vive_vctt_store_joint(uint64_t, uint64_t, uint64_t);
bool ff_vive_vctt_tail(uint64_t, uint64_t *);
bool ff_vive_vctt_tree(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vctt_ts(uint64_t, uint64_t);
bool ff_vive_vctt_unit(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vctt_y(uint64_t, uint64_t *);
#endif
