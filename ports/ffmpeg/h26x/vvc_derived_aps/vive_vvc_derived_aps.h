/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DERIVED_APS_H
#define VIVE_VVC_DERIVED_APS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_aps_coefficients(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10);
bool vive_vvc_aps_scaling(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, uint8_t *p7, size_t n7, uint8_t *p8, size_t n8, uint64_t x9, uint64_t x10);
bool vive_vvc_aps_publish(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool ff_vive_vaps_alf_count(uint64_t, uint64_t, uint64_t);
bool ff_vive_vaps_alf_rows(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vaps_alf_syntax(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vaps_derive_scaling(uint64_t);
bool ff_vive_vaps_new_alf(uint64_t, uint64_t *);
bool ff_vive_vaps_new_scaling(uint64_t, uint64_t *);
bool ff_vive_vaps_publish_alf(uint64_t, uint64_t);
bool ff_vive_vaps_publish_lmcs(uint64_t, uint64_t);
bool ff_vive_vaps_publish_scaling(uint64_t, uint64_t);
#endif
