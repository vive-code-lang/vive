/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CTU_FILTERS_H
#define VIVE_VVC_CTU_FILTERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_ctu_alf_params(uint64_t, uint8_t *p1, size_t n1, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvc_ctu_bind_deblock(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1);
bool vive_vvc_ctu_sao_params(uint64_t, uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvc_ctu_sao_source(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_vcf_alf_alt(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcf_alf_aps(uint64_t, uint64_t *);
bool ff_vive_vcf_alf_cc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcf_alf_chroma_count(uint64_t, uint64_t *);
bool ff_vive_vcf_alf_cross_count(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcf_alf_fixed(uint64_t, uint64_t *);
bool ff_vive_vcf_alf_flag(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcf_alf_prev(uint64_t, uint64_t *);
bool ff_vive_vcf_sao_abs(uint64_t, uint64_t *);
bool ff_vive_vcf_sao_band(uint64_t, uint64_t *);
bool ff_vive_vcf_sao_edge(uint64_t, uint64_t *);
bool ff_vive_vcf_sao_merge(uint64_t, uint64_t *);
bool ff_vive_vcf_sao_sign(uint64_t, uint64_t *);
bool ff_vive_vcf_sao_type(uint64_t, uint64_t *);
#endif
