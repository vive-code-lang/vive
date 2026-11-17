/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_gain.h"

#if !USE_FIXED
bool ff_vive_aac_coupling_pow(uint64_t scale, uint64_t gain, uint64_t sign, uint64_t *result)
{
    float value = GET_GAIN(av_int2float((uint32_t)scale), (int32_t)gain);
    if (sign)
        value *= (int32_t)sign;
    *result = av_float2int(value);
    return true;
}
#endif

static int AAC_RENAME(vive_coupling_gains)(GetBitContext *gb, ChannelElement *che, int num,
                                         int sign, INTFLOAT scale)
{
    const SingleChannelElement *sce = &che->ch[0];
    ChannelCoupling *coup = &che->coup;
    uint64_t end, range;
    int start = get_bits_count(gb);
    int64_t cap = UNCHECKED_BITSTREAM_READER ? -1 : gb->size_in_bits_plus8;
#if USE_FIXED
    ViveAACCoupling *apply = vive_aac_coupling_fixed;
    uint32_t raw_scale = scale, unit = 0x44800000;
#else
    ViveAACCoupling *apply = vive_aac_coupling_float;
    uint32_t raw_scale = av_float2int(scale), unit = av_float2int(1.0f);
#endif
    if (!apply(gb->buffer, (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
               start, cap, (const uint8_t *)ff_vlc_scalefactors, sizeof(ff_vlc_scalefactors),
               (const uint8_t *)sce->band_type, sizeof(sce->band_type),
               (uint8_t *)coup->gain, sizeof(coup->gain), num, sce->ics.num_window_groups * sce->ics.max_sfb,
               FF_ARRAY_ELEMS(coup->gain[0]), sizeof(sce->band_type[0]), HAVE_BIGENDIAN, unit,
               coup->coupling_point == AFTER_IMDCT, sign, raw_scale, &end, &range))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gb, (int)end - start);
    return range ? AVERROR(ERANGE) : 0;
}
