/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_HORIZONTAL_DISPATCH_H
#define VIVE_SWS_HORIZONTAL_DISPATCH_H

typedef void (*ViveHorizontalFn)(SwsInternal *, int16_t *, int, const uint8_t *,
                                 const int16_t *, const int32_t *, int);

enum ViveHorizontalProfile {
    VIVE_HORIZONTAL_PORTABLE,
    VIVE_HORIZONTAL_NEON,
    VIVE_HORIZONTAL_SSE,
    VIVE_HORIZONTAL_AVX2,
    VIVE_HORIZONTAL_ARM32,
    VIVE_HORIZONTAL_LSX
};

void ff_vive_sws_select_horizontal(SwsInternal *c, ViveHorizontalFn *slot,
                                  enum ViveHorizontalProfile profile);
#endif
