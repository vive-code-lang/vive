/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IDCTDSP_H
#define VIVE_IDCTDSP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_idct_select(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vive_idct_permutation(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_idct_scan(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t);
bool vive_idct_pixels(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_idct_simple(uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_idct_ref_image(uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_idct_faan_transform(uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_idct_xvid_transform(uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_idct_ppc_transform(uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t);
#endif
