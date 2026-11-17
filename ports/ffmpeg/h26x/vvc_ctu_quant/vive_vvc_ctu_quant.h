/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CTU_QUANT_H
#define VIVE_VVC_CTU_QUANT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_ctu_chroma_qp(uint64_t);
bool vive_vvc_ctu_chroma_qp_index(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_fill_coding(uint8_t *p0, size_t n0, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvc_ctu_fill_transform(uint8_t *p0, size_t n0, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvc_ctu_luma_qp(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_vcq_center(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcq_chroma(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vcq_chroma_entry(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vcq_delta_abs(uint64_t, uint64_t *);
bool ff_vive_vcq_delta_negative(uint64_t, uint64_t *);
bool ff_vive_vcq_finish_first(uint64_t);
bool ff_vive_vcq_luma(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vcq_mark_delta(uint64_t);
bool ff_vive_vcq_previous(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcq_prior(uint64_t, uint64_t);
bool ff_vive_vcq_publish_c(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcq_publish_y(uint64_t, uint64_t);
bool ff_vive_vcq_tile(uint64_t, uint64_t, uint64_t *);
#endif
