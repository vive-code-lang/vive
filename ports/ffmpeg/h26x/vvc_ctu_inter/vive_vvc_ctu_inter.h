/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CTU_INTER_H
#define VIVE_VVC_CTU_INTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vci_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_read_general(uint64_t, uint64_t *);
bool ff_vci_set_general(uint64_t, uint64_t);
bool ff_vci_merge_limits(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_start_merge(uint64_t, uint64_t, uint64_t);
bool ff_vci_set_pred(uint64_t, uint64_t);
bool ff_vci_merge_idx(uint64_t, uint64_t *);
bool ff_vci_merge_ibc(uint64_t, uint64_t, uint64_t *);
bool ff_vci_store_motion(uint64_t);
bool ff_vci_merge_initial(uint64_t, uint64_t *, uint64_t *);
bool ff_vci_subblock_flag(uint64_t, uint64_t *);
bool ff_vci_set_subblock(uint64_t, uint64_t);
bool ff_vci_subblock_idx(uint64_t, uint64_t, uint64_t *);
bool ff_vci_subblock_motion(uint64_t, uint64_t);
bool ff_vci_merge_features(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_regular_flag(uint64_t, uint64_t, uint64_t *);
bool ff_vci_mmvd_flag(uint64_t, uint64_t *);
bool ff_vci_set_mmvd(uint64_t, uint64_t);
bool ff_vci_mmvd_cand(uint64_t, uint64_t *);
bool ff_vci_mmvd_offset(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vci_choose_motion(uint64_t, uint64_t, uint64_t);
bool ff_vci_field_header(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_field_lane(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_field_put(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vci_field_ref(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_field_header_set(uint64_t, uint64_t, uint64_t);
bool ff_vci_store_field(uint64_t);
bool ff_vci_motion_header(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vci_motion_lane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vci_ciip_flag(uint64_t, uint64_t *);
bool ff_vci_set_ciip(uint64_t, uint64_t);
bool ff_vci_planar(uint64_t);
bool ff_vci_mark_gpm(uint64_t, uint64_t);
bool ff_vci_gpm_part(uint64_t, uint64_t *);
bool ff_vci_set_partition(uint64_t, uint64_t);
bool ff_vci_gpm_idx(uint64_t, uint64_t, uint64_t *);
bool ff_vci_gpm_motion(uint64_t, uint64_t, uint64_t);
bool ff_vci_store_gpm(uint64_t);
bool ff_vci_features(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_subblocks(uint64_t, uint64_t, uint64_t);
bool ff_vci_abs0(uint64_t, uint64_t *);
bool ff_vci_abs1(uint64_t, uint64_t *);
bool ff_vci_abs_more(uint64_t, uint64_t *);
bool ff_vci_sign(uint64_t, uint64_t *);
bool ff_vci_put_mv(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vci_ibc_limit(uint64_t, uint64_t *);
bool ff_vci_mvp_flag(uint64_t, uint64_t *);
bool ff_vci_syntax_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vci_amvr(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vci_predict_ibc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vci_pred_flag(uint64_t, uint64_t, uint64_t *);
bool ff_vci_affine_flag(uint64_t, uint64_t *);
bool ff_vci_set_affine(uint64_t, uint64_t);
bool ff_vci_affine_type(uint64_t, uint64_t *);
bool ff_vci_set_model(uint64_t, uint64_t);
bool ff_vci_ref_config(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vci_sym_flag(uint64_t, uint64_t *);
bool ff_vci_set_sym(uint64_t, uint64_t);
bool ff_vci_ref_idx(uint64_t, uint64_t, uint64_t *);
bool ff_vci_set_reference(uint64_t, uint64_t, uint64_t);
bool ff_vci_halfpel(uint64_t, uint64_t);
bool ff_vci_pic_weights(uint64_t, uint64_t *);
bool ff_vci_weight(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vci_no_backward(uint64_t, uint64_t *);
bool ff_vci_bcw(uint64_t, uint64_t, uint64_t *);
bool ff_vci_set_bcw(uint64_t, uint64_t);
bool ff_vci_predict_affine(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vci_predict(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vci_get_mv(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vci_store_subblocks(uint64_t);
bool ff_vci_history(uint64_t);
bool ff_vci_kinds(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_refine_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_ref(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vci_set_refine(uint64_t, uint64_t, uint64_t);
bool ff_vci_dmvr(uint64_t, uint64_t *);
bool ff_vci_fill_intra(uint64_t, uint64_t);
bool ff_vci_copy_grid(uint64_t);
bool vive_vvc_ctu_inter_data(uint64_t x0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result);
bool vive_vvc_ctu_inter_copy(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6);
#endif
