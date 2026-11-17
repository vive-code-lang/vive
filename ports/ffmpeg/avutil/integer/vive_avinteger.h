/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVINTEGER_H
#define VIVE_AVINTEGER_H
#include <stdbool.h>
#include <stdint.h>

typedef bool ViveAvintBinary(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t *, uint64_t *);
extern ViveAvintBinary vive_avint_add, vive_avint_sub, vive_avint_mul;
bool vive_avint_cmp(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avint_log2(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avint_shift(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_avint_divmod(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_avint_from64(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_avint_to64(uint64_t, uint64_t, uint64_t *);
#endif
