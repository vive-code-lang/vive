/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Build-time arithmetic-order probe derived from FFmpeg 8.1.1's Layer III
   antialias loop and csa_table (Fabrice Bellard and FFmpeg contributors). */
#ifndef VIVE_MPA_ANTIALIAS_ORDER_H
#define VIVE_MPA_ANTIALIAS_ORDER_H
#include <stdint.h>
#include <string.h>

static const float mpa_aa_angles[8][2] = {
    { 0x1.b70950p-1f, -0x1.076bfep-1f },
    { 0x1.c373b0p-1f, -0x1.e30db6p-2f },
    { 0x1.e635bap-1f, -0x1.40e606p-2f },
    { 0x1.f77502p-1f, -0x1.748ee8p-3f },
    { 0x1.fdb482p-1f, -0x1.83603ap-4f },
    { 0x1.ff91fap-1f, -0x1.4f970ep-5f },
    { 0x1.fff2cap-1f, -0x1.d1423ap-7f },
    { 0x1.ffff1ap-1f, -0x1.e4f68cp-9f },
};

static void mpa_aa_order_bands(float *band, int count)
{
    for (int i = 0; i < count; i++, band += 18) {
#define MPA_AA(j) do { \
        float x = band[-1-(j)], y = band[j]; \
        band[-1-(j)] = x * mpa_aa_angles[j][0] - y * mpa_aa_angles[j][1]; \
        band[j] = x * mpa_aa_angles[j][1] + y * mpa_aa_angles[j][0]; \
    } while (0)
        MPA_AA(0); MPA_AA(1); MPA_AA(2); MPA_AA(3);
        MPA_AA(4); MPA_AA(5); MPA_AA(6); MPA_AA(7);
#undef MPA_AA
    }
}

/* Call under FE_UPWARD, after ruling out contraction. With upper=0 and
   lower=1+2^-23, the subtracted negative product rounds down in magnitude.
   When the compiler folds its sign into the coefficient, the product rounds
   up instead. All eight distinct pairs participate in the native vectorization. */
static int mpa_aa_order_upward(void)
{
    static void (*volatile analyze)(float *, int) = mpa_aa_order_bands;
    float samples[576] = {0};
    for (int j = 0; j < 8; j++) samples[18+j] = 0x1.000002p0f;
    analyze(samples + 18, 31);
    int add = 0, sub = 0;
    for (int j = 0; j < 8; j++) {
        uint32_t result, sine;
        memcpy(&sine, &mpa_aa_angles[j][1], sizeof(sine));
        memcpy(&result, &samples[17-j], sizeof(result));
        sine &= 0x7fffffff;
        sub += result == sine + 1;
        add += result == sine + 2;
    }
    return add == 8 ? 1 : sub == 8 ? 0 : -1;
}
#endif
