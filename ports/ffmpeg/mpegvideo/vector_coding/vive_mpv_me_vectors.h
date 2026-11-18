/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mpv_me_fcode(const uint8_t *mv,size_t n_mv,const uint8_t *types,size_t n_types,
                       const uint8_t *var,size_t n_var,const uint8_t *predicted,size_t n_pred,
                       const uint8_t *tab,size_t n_tab,uint8_t *totals,size_t n_totals,uint64_t w,
                       uint64_t h,uint64_t stride,uint64_t count,uint64_t select,uint64_t zero,
                       uint64_t bframe,uint64_t range,uint64_t msmpeg,uint64_t mpeg2,uint64_t big,
                       uint64_t *code);
bool vive_mpv_me_fix_four(const uint8_t *mv,size_t n_mv,uint8_t *types,size_t n_types,
                          uint8_t *picture,size_t n_pic,uint64_t w,uint64_t h,uint64_t stride,
                          uint64_t b8stride,uint64_t fcode,uint64_t short_range,uint64_t range,
                          uint64_t four,uint64_t replacement,uint64_t inter4,uint64_t big);
bool vive_mpv_me_fix_long(const uint8_t *field,size_t n_field,uint8_t *types,size_t n_types,
                          uint8_t *mv,size_t n_mv,uint64_t w,uint64_t h,uint64_t stride,uint64_t fcode,
                          uint64_t short_range,uint64_t range,uint64_t select,uint64_t field_id,
                          uint64_t truncate,uint64_t intra,uint64_t big);
#endif
