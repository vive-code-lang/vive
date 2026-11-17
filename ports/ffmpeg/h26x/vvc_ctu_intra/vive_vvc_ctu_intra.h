/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CTU_INTRA_H
#define VIVE_VVC_CTU_INTRA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_ctu_chroma_mode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_intra_c(uint64_t);
bool vive_vvc_ctu_intra_y(uint64_t);
bool vive_vvc_ctu_lfnst(uint64_t, uint64_t *);
bool vive_vvc_ctu_luma_candidate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_mts(uint64_t, uint64_t *);

bool ff_vive_vci_adjacent(uint64_t, uint64_t *);
bool ff_vive_vci_apply(uint64_t, uint64_t, uint64_t);
bool ff_vive_vci_bd_c(uint64_t, uint64_t *);
bool ff_vive_vci_bd_y(uint64_t, uint64_t *);
bool ff_vive_vci_block(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vci_cclm(uint64_t, uint64_t *);
bool ff_vive_vci_cclm_index(uint64_t, uint64_t *);
bool ff_vive_vci_cells(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vci_chroma_bin(uint64_t, uint64_t *);
bool ff_vive_vci_current(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vci_dir_c(uint64_t, uint64_t *);
bool ff_vive_vci_dir_y(uint64_t, uint64_t *);
bool ff_vive_vci_fill_mip(uint64_t, uint64_t);
bool ff_vive_vci_index(uint64_t, uint64_t *);
bool ff_vive_vci_isp(uint64_t, uint64_t *);
bool ff_vive_vci_isp_map(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vci_lcell(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vci_lfnst(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vci_low(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vci_mip(uint64_t, uint64_t *);
bool ff_vive_vci_mip_mode(uint64_t, uint64_t *);
bool ff_vive_vci_mpm(uint64_t, uint64_t *);
bool ff_vive_vci_mts(uint64_t, uint64_t *);
bool ff_vive_vci_mts_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vci_not_planar(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vci_partition(uint64_t, uint64_t);
bool ff_vive_vci_publish_c(uint64_t, uint64_t);
bool ff_vive_vci_publish_y(uint64_t, uint64_t);
bool ff_vive_vci_ref(uint64_t, uint64_t *);
bool ff_vive_vci_remainder(uint64_t, uint64_t *);
bool ff_vive_vci_sample(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vci_set_direct(uint64_t, uint64_t);
bool ff_vive_vci_set_ref(uint64_t, uint64_t);
bool ff_vive_vci_store_bd_c(uint64_t, uint64_t);
bool ff_vive_vci_store_bd_y(uint64_t, uint64_t);
bool ff_vive_vci_store_isp(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vci_store_mip(uint64_t, uint64_t);
bool ff_vive_vci_tools(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vci_transform(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vci_transpose(uint64_t, uint64_t *);
bool ff_vive_vci_ts(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vci_tu(uint64_t, uint64_t *, uint64_t *);
#endif
