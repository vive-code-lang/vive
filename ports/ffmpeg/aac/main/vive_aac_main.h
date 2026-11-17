/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_MAIN_H
#define VIVE_AAC_MAIN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_main_read(const uint8_t *src,size_t bytes,uint64_t start,uint64_t cap,uint64_t rate,
                        uint64_t max_sfb,uint64_t old_group,uint8_t *used,size_t used_bytes,
                        uint64_t *cursor,uint64_t *group,uint64_t *invalid);
typedef bool vive_main_apply_fn(uint8_t *state,size_t state_bytes,uint8_t *coeffs,size_t coeff_bytes,
                                const uint8_t *offsets,size_t offset_bytes,const uint8_t *used,size_t used_bytes,
                                uint64_t rate,uint64_t sequence,uint64_t initialized,uint64_t present,uint64_t group,
                                uint64_t start_band,uint64_t start_bin,uint64_t big,uint64_t profile,
                                uint64_t *band,uint64_t *bin,uint64_t *enabled,uint64_t *complete);
extern vive_main_apply_fn vive_aac_main_apply, vive_aac_main_apply_fixed;
#endif
