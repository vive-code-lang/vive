/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DEBLOCK_STRENGTH_H
#define VIVE_VVC_DEBLOCK_STRENGTH_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vvc_bs_lengths(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vbs_ctu(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vbs_neighbours(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vbs_cu(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vbs_tu(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vbs_derive(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvc_bs_ctu(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3);
bool ff_vbs_grid(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vbs_block(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vbs_rules(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vbs_refs(uint64_t, uint64_t *);
bool ff_vbs_subpic(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vbs_virtual(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vbs_refs_before(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vbs_poc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_bs_edges(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, const uint8_t *p7, size_t n7, const uint8_t *p8, size_t n8, uint8_t *p9, size_t n9, uint8_t *p10, size_t n10, uint8_t *p11, size_t n11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t x19);
#endif
