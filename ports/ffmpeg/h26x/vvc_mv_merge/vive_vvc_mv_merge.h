/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MV_MERGE_H
#define VIVE_VVC_MV_MERGE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_mv_merge_parameters(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool ff_vive_vmm_neighbour(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vmm_temporal(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_vvc_mv_merge(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14);
bool ff_vive_vmm_poc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_mv_mvp(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t *result);
bool ff_vive_vmm_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vmm_affine(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_vvc_mvp_from_neighbours(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t *result);
#endif
