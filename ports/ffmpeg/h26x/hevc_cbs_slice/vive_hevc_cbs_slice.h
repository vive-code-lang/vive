/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CBS_SLICE_H
#define VIVE_HEVC_CBS_SLICE_H
#include <stdbool.h>
#include <stdint.h>

#define CSL0(member) bool ff_csl_field_##member(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define CSL1 CSL0
#define CSL2 CSL0
#define CSL_PARAM(owner, member) bool ff_csl_param_##member(uint64_t, uint64_t *);
#include "hevc_cbs_slice_members.inc"
#undef CSL0
#undef CSL1
#undef CSL2
#undef CSL_PARAM
bool ff_csl_nal(uint64_t, uint64_t *);
bool ff_csl_pps(uint64_t, uint64_t, uint64_t *);
bool ff_csl_sps(uint64_t, uint64_t);
bool ff_csl_embedded(uint64_t, uint64_t);
bool ff_csl_rps(uint64_t, uint64_t);
bool ff_csl_counts(uint64_t, uint64_t *, uint64_t *);
bool ff_csl_negative(uint64_t, uint64_t, uint64_t *);
bool ff_csl_positive(uint64_t, uint64_t, uint64_t *);
bool ff_csl_long(uint64_t, uint64_t, uint64_t *);
bool ff_csl_no_slot(uint64_t);
bool ff_csl_excess(uint64_t, uint64_t);
bool ff_csl_align(uint64_t);
bool vive_hevc_cbs_slice_grid(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_hevc_cbs_slice_parameters(uint64_t, uint64_t *, uint64_t *);
bool vive_hevc_cbs_slice_segment(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
