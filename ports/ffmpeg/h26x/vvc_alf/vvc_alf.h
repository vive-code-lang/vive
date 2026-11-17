/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_ALF_H
#define VIVE_VVC_ALF_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_alf_pixels(const uint8_t *,size_t,uint8_t *,size_t,const uint8_t *,size_t,
    const uint8_t *,size_t,uint64_t origin,uint64_t target,uint64_t ss,uint64_t ds,
    uint64_t w,uint64_t h,uint64_t vb,uint64_t depth,uint64_t big,uint64_t chroma);
bool vive_vvc_alf_cross(const uint8_t *,size_t,uint8_t *,size_t,const uint8_t *,size_t,
    uint64_t origin,uint64_t target,uint64_t ss,uint64_t ds,uint64_t w,uint64_t h,
    uint64_t hx,uint64_t hy,uint64_t vb,uint64_t depth,uint64_t big);
bool vive_vvc_alf_classify(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,
    uint64_t origin,uint64_t stride,uint64_t w,uint64_t h,uint64_t vb,uint64_t depth,uint64_t big);
bool vive_vvc_alf_coeff(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
    const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t depth,uint64_t big);
#endif
#endif
