/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_UNIT_H
#define VIVE_HEVC_UNIT_H
#include <stdbool.h>
#include <stdint.h>

bool vive_hevc_transform_scans(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_hevc_transform_unit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t);

bool ff_vive_tu_format(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tu_neighbours(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tu_intra(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tu_flag(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tu_qp_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tu_qp_abs(uint64_t, uint64_t *);
bool ff_vive_tu_qp_sign(uint64_t, uint64_t *);
bool ff_vive_tu_qp_delta(uint64_t, uint64_t);
bool ff_vive_tu_qp_invalid(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tu_qp_update(uint64_t);
bool ff_vive_tu_chroma_qp_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tu_chroma_qp_flag(uint64_t, uint64_t *);
bool ff_vive_tu_chroma_index(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tu_chroma_offsets(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tu_store_offsets(uint64_t, uint64_t, uint64_t);
bool ff_vive_tu_cross_flag(uint64_t, uint64_t);
bool ff_vive_tu_residual(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tu_cross(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tu_uncoded(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
