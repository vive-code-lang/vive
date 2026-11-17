/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_ITX_H
#define VIVE_VVC_ITX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_inverse_line(uint8_t *,size_t,uint8_t *,size_t,const uint8_t *,size_t,
                           uint64_t origin,uint64_t step,uint64_t size,uint64_t nz,uint64_t cosine,uint64_t big);
bool vive_vvc_lfnst(const uint8_t *,size_t,uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
                    const uint8_t *,size_t,uint64_t inputs,uint64_t outputs,uint64_t pred,uint64_t idx,uint64_t bits,uint64_t big);
bool vive_vvc_bdpcm(uint8_t *,size_t,uint64_t w,uint64_t h,uint64_t vertical,uint64_t bits,uint64_t big);
bool vive_vvc_color_transform(uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t bits,uint64_t big);
bool vive_vvc_add_residual(uint8_t *,size_t,const uint8_t *,size_t,uint64_t origin,uint64_t stride,
                           uint64_t w,uint64_t h,uint64_t depth,uint64_t big);
bool vive_vvc_joint_residual(const uint8_t *,size_t,uint8_t *,size_t,uint64_t sign,uint64_t shift,uint64_t big);
bool vive_vvc_joint_inplace(uint8_t *,size_t,uint64_t sign,uint64_t shift,uint64_t big);
#endif
#endif
