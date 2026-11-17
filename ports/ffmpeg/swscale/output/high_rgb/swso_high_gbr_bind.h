/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef SWSO_HIGH_GBR_BIND_H
#define SWSO_HIGH_GBR_BIND_H
#define SWSO_GBR_FN(name) \
    void name(SwsInternal *c, const int16_t *yw, const int16_t **yr, int yn, \
              const int16_t *cw, const int16_t **ur, const int16_t **vr, int cn, \
              const int16_t **ar, uint8_t **dst, int width, int y)
#if ARCH_X86_64
SWSO_GBR_FN(ff_vive_sws_gbr4);
SWSO_GBR_FN(ff_vive_sws_gbr8);
#endif
#if ARCH_X86
void ff_vive_sws_bind_high_gbr(SwsInternal *c, yuv2anyX_fn original);
#endif
#endif
