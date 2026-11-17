/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CABAC_H
#define VIVE_VVC_CABAC_H
#include <stddef.h>
#include "vvc_bin_abi.h"
bool vive_vcb_model(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vcb_init(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_bypass(uint64_t, uint64_t *);
bool vive_vcb_bits(uint64_t, uint64_t, uint64_t *);
bool vive_vcb_truncated(uint64_t, uint64_t, uint64_t *);
bool vive_vcb_stream_egk(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_stream_limited(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_stream_bits(uint64_t, uint64_t, uint64_t *);
bool vive_vcb_sao_merge(uint64_t, uint64_t *);
bool vive_vcb_sao_type(uint64_t, uint64_t *);
bool vive_vcb_sao_abs(uint64_t, uint64_t, uint64_t *);
bool vive_vcb_alf_flag(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_alf_aps(uint64_t, uint64_t *);
bool vive_vcb_alf_alt(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_alf_index(uint64_t, uint64_t, uint64_t *);
bool vive_vcb_alf_cross(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_act(uint64_t, uint64_t *);
bool vive_vcb_chroma_qp_flag(uint64_t, uint64_t *);
bool vive_vcb_tu_cb(uint64_t, uint64_t, uint64_t *);
bool vive_vcb_tu_cr(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_tu_luma(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_delta_qp(uint64_t, uint64_t *);
bool vive_vcb_chroma_qp_idx(uint64_t, uint64_t, uint64_t *);
bool vive_vcb_neighbors(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_vcb_inc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_split_flag(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_split_mode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcb_non_inter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vcb_restart(uint64_t local, uint64_t *valid);
bool ff_vcb_reset_rice(uint64_t local);
bool ff_vcb_alf(uint64_t local, uint64_t x, uint64_t y, uint64_t component, uint64_t cc, uint64_t *v);
bool ff_vcb_grid(uint64_t local, uint64_t *pitch, uint64_t *ctb_log, uint64_t *min_log, uint64_t *left, uint64_t *top);
bool ff_vcb_tables(uint64_t local, uint64_t ch, uint64_t *height, uint64_t *width, uint64_t *depth, uint64_t *mode);
bool ff_vcb_byte(uint64_t storage, uint64_t index, uint64_t *value);
#endif
