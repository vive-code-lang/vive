/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#ifdef VIVE_AMR_BITS_LOCAL
#include VIVE_AMR_BITS_LOCAL
#else
#include <vive_amr_bits.h>
#endif

static inline bool ff_vive_amr_unpack(void *frame, size_t frame_bytes, const uint8_t *payload,
                                      size_t payload_bytes, ViveAMRBitMap table)
{
    return vive_amr_unpack(payload, payload_bytes, table.data,
                           table.bytes, frame, frame_bytes, sizeof(R_TABLE_TYPE), HAVE_BIGENDIAN);
}

static inline void ff_vive_amrnb_pitch(int *lag, int *fraction, unsigned mode,
                                       unsigned subframe, unsigned index, unsigned previous)
{
    uint64_t integer, fraction_plus_two;
    vive_amrnb_pitch(mode, subframe, index, previous, &integer, &fraction_plus_two);
    *lag = (int)integer;
    *fraction = (int)fraction_plus_two - 2;
}

static inline void ff_vive_amrnb_gains(unsigned mode, unsigned subframe, unsigned pitch,
                                       unsigned fixed, unsigned even0, unsigned even2,
                                       float *pitch_gain, float *fixed_gain)
{
    uint64_t gain, factor;
    vive_amrnb_gains(mode, subframe, pitch, fixed, even0, even2, &gain, &factor);
    *pitch_gain = av_int2float((uint32_t)gain);
    *fixed_gain = av_int2float((uint32_t)factor);
}

static inline int ff_vive_amrnb_sparse_low(unsigned mode, unsigned subframe,
                                          const uint16_t *pulses, int *x, float *y)
{
    uint64_t shape;
    vive_amrnb_sparse_low(mode, subframe, pulses[0], pulses[1], &shape);
    const int count = shape & 7;
    unsigned signs = (shape >> 3) & 15;
    shape >>= 7;
    /* Two positions are written when the 5.9 kbit/s pulses coincide. */
    for (int i = 0; i < (count < 2 ? 2 : count); i++, shape >>= 6)
        x[i] = shape & 63;
    for (int i = 0; i < count; i++, signs >>= 1)
        y[i] = signs & 1 ? 1.0f : -1.0f;
    return count;
}

static inline void ff_vive_amrnb_five_tracks(const uint16_t *indices, const uint8_t *gray,
                                            int *x, float *y)
{
    vive_acelp_five_tracks((const uint8_t *)indices, 10 * sizeof(*indices), gray, 8,
                          3, HAVE_BIGENDIAN, (uint8_t *)x, 10 * sizeof(*x),
                          (uint8_t *)y, 10 * sizeof(*y));
}

static inline void ff_vive_amrnb_eight_pulses(const uint16_t *indices, int *x, float *y)
{
    vive_amrnb_eight_pulses((const uint8_t *)indices, 7 * sizeof(*indices), HAVE_BIGENDIAN,
                           (uint8_t *)x, 8 * sizeof(*x), (uint8_t *)y, 8 * sizeof(*y));
}

static inline void ff_vive_amrwb_pitch(int *lag, int *fraction, uint8_t *base,
                                       unsigned mode, unsigned subframe, unsigned index)
{
    uint64_t integer, fraction_plus_two, next_base;
    vive_amrwb_pitch(mode, subframe, index, *base, &integer, &fraction_plus_two, &next_base);
    *lag = (int)integer;
    *fraction = (int)fraction_plus_two - 2;
    *base = (uint8_t)next_base;
}
