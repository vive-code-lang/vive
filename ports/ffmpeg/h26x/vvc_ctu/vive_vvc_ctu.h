/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CTU_H
#define VIVE_VVC_CTU_H
#include <stdbool.h>
#include <stdint.h>

bool vive_vvc_ctu_channel_range(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_vvc_ctu_dual(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_mode_rule(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_partition(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_splits(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_vct_groups(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vct_leaf(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vct_limits(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vct_non_inter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vct_reset_chroma(uint64_t);
bool ff_vive_vct_reset_luma(uint64_t, uint64_t, uint64_t);
bool ff_vive_vct_split_flag(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vct_split_kind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vct_store_msm(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
