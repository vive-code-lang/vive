/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_INTRA_TRANSFORM_QUANT_DECL_H
#define VIVE_VVC_INTRA_TRANSFORM_QUANT_DECL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_it_l_block(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_it_l_gather(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_it_l_grid(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_it_l_intra(uint64_t, uint64_t, uint64_t *);
bool ff_vive_it_l_inverse(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_it_l_mip(uint64_t, uint64_t, uint64_t *);
bool ff_vive_it_l_prediction(uint64_t, uint64_t, uint64_t *);
bool ff_vive_it_l_scatter(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_it_l_wide(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_it_q_base(uint64_t, uint64_t, uint64_t *);
bool ff_vive_it_q_depth(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_it_q_lists(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_it_q_save(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_it_q_default(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_it_q_matrix(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_it_q_dc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_it_q_shape(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_it_q_unit(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_it_q_warn(uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_it_qp(uint64_t job, uint64_t block);
bool vive_vvc_it_scale_scan(uint8_t *coeffs, size_t bytes, const uint8_t *matrix, size_t matrix_bytes,
                            uint64_t dc, uint64_t use_dc, uint64_t bits, uint64_t scale, uint64_t shift,
                            uint64_t offset, uint64_t log_w, uint64_t log_h, uint64_t matrix_log,
                            uint64_t min_x, uint64_t min_y, uint64_t max_x, uint64_t max_y, uint64_t big);
#endif
#endif
