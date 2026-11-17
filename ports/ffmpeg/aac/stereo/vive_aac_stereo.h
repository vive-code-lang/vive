/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_STEREO_H
#define VIVE_AAC_STEREO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_stereo_read(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                          uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *);

typedef bool ViveAACStereoApply(uint8_t *,size_t,uint8_t *,size_t,const uint8_t *,size_t,
                                const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
                                const uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                                uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,
                                uint64_t *,uint64_t *,uint64_t *);
ViveAACStereoApply vive_aac_stereo_apply,vive_aac_stereo_apply_fixed;
#endif
