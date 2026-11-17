/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "spectral_vive.h"
#include "noise_dsp_vive.h"
#include "coupling_read_vive.h"
#include "gain_cce_vive.h"

#if USE_FIXED
#define AAC_BLOCK(name) ff_vive_aac_block_fixed_##name
#define AAC_SPECTRUM_WORKER vive_aac_spectrum_block_fixed
#define AAC_COUPLING_WORKER vive_aac_cce_block_fixed
#else
#define AAC_BLOCK(name) ff_vive_aac_block_float_##name
#define AAC_SPECTRUM_WORKER vive_aac_spectrum_block_float
#define AAC_COUPLING_WORKER vive_aac_cce_block_float
#endif
#define AAC_BLOCK_LEAF(name, ...) bool AAC_BLOCK(name)(__VA_ARGS__); bool AAC_BLOCK(name)(__VA_ARGS__)

typedef struct ViveAACBlock {
    AACDecContext *ac;
    GetBitContext *gb;
    SingleChannelElement *sce;
    const Pulse *pulse;
    ChannelElement *coupling;
} ViveAACBlock;

static inline ViveAACBlock *vive_aac_block(uint64_t handle)
{
    return (ViveAACBlock *)(uintptr_t)handle;
}

AAC_BLOCK_LEAF(band, uint64_t handle, uint8_t *dst, size_t n, uint64_t groups, uint64_t width,
               uint64_t book, uint64_t index, uint64_t *status)
{
    ViveAACBlock *j = vive_aac_block(handle);
    *status = AAC_RENAME(vive_spectral_band)(j->ac, j->gb, dst, n, groups, width, book,
                                             j->sce->AAC_RENAME(sf)[index]);
    return true;
}

AAC_BLOCK_LEAF(noise, uint64_t handle, uint8_t *dst, size_t n, uint64_t index, uint64_t *status)
{
    ViveAACBlock *j = vive_aac_block(handle);
    *status = AAC_RENAME(vive_noise_window)(j->ac, (void *)dst, n / sizeof(INTFLOAT),
                                            j->sce->AAC_RENAME(sf)[index]);
    return true;
}

AAC_BLOCK_LEAF(pulses, uint64_t handle, uint8_t *dst, size_t n, uint64_t *status)
{
    ViveAACBlock *j = vive_aac_block(handle);
    *status = AAC_RENAME(vive_apply_pulses)(j->pulse, j->sce, dst, n);
    return true;
}

#if USE_FIXED
AAC_BLOCK_LEAF(dequant, uint64_t handle, uint8_t *out, size_t n, uint64_t index, uint64_t *status)
{
    ViveAACBlock *j = vive_aac_block(handle);
    uint64_t overflow;
    if (!vive_aac_spectral_dequant_fixed(out, n, (const uint8_t *)ff_cbrt_tab_fixed,
                                         sizeof(ff_cbrt_tab_fixed), (uint32_t)j->sce->sf_fixed[index],
                                         HAVE_BIGENDIAN, &overflow)) {
        *status = AVERROR_INVALIDDATA;
        return true;
    }
    if (overflow)
        av_log(j->ac->avctx, AV_LOG_ERROR, "Overflow in subband_scale()\n");
    *status = 0;
    return true;
}
#endif

static int AAC_RENAME(decode_spectrum_and_dequant)(AACDecContext *ac, GetBitContext *gb,
                                                   const Pulse *pulse, SingleChannelElement *sce)
{
    ViveAACBlock job = { .ac = ac, .gb = gb, .sce = sce, .pulse = pulse };
    const IndividualChannelStream *ics = &sce->ics;
    uint64_t status;
    return AAC_SPECTRUM_WORKER((uintptr_t)&job, ics->group_len, sizeof(ics->group_len),
            (const uint8_t *)ics->swb_offset, (ics->num_swb + 1) * sizeof(*ics->swb_offset),
            (const uint8_t *)sce->band_type, sizeof(sce->band_type),
            (uint8_t *)sce->AAC_RENAME(coeffs), sizeof(sce->AAC_RENAME(coeffs)),
            ics->num_windows, ics->num_window_groups, ics->max_sfb, sizeof(sce->band_type[0]),
            HAVE_BIGENDIAN, !!pulse, &status) ? (int)status : AVERROR_INVALIDDATA;
}

AAC_BLOCK_LEAF(cce_header, uint64_t handle, uint64_t *status, uint64_t *groups,
               uint64_t *sign, uint64_t *scale)
{
    ViveAACBlock *j = vive_aac_block(handle);
    int count = 0, polarity = 0;
    INTFLOAT raw = 0;
    *status = AAC_RENAME(vive_cce_header)(j->gb, &j->coupling->coup, &count, &polarity, &raw);
    *groups = count;
    *sign = polarity;
#if USE_FIXED
    *scale = raw;
#else
    *scale = av_float2int(raw);
#endif
    return true;
}

AAC_BLOCK_LEAF(cce_ics, uint64_t handle, uint64_t *status)
{
    ViveAACBlock *j = vive_aac_block(handle);
    *status = ff_aac_decode_ics(j->ac, j->sce, j->gb, 0, 0);
    return true;
}

AAC_BLOCK_LEAF(cce_gains, uint64_t handle, uint64_t groups, uint64_t sign, uint64_t scale, uint64_t *status)
{
    ViveAACBlock *j = vive_aac_block(handle);
#if USE_FIXED
    INTFLOAT raw = (int)scale;
#else
    INTFLOAT raw = av_int2float(scale);
#endif
    *status = AAC_RENAME(vive_coupling_gains)(j->gb, j->coupling, groups, sign, raw);
    return true;
}

static int AAC_RENAME(decode_cce)(AACDecContext *ac, GetBitContext *gb, ChannelElement *che)
{
    ViveAACBlock job = { .ac = ac, .gb = gb, .sce = &che->ch[0], .coupling = che };
    uint64_t status;
    return AAC_COUPLING_WORKER((uintptr_t)&job, &status) ? (int)status : AVERROR_INVALIDDATA;
}
#undef AAC_BLOCK_LEAF
#undef AAC_COUPLING_WORKER
#undef AAC_SPECTRUM_WORKER
#undef AAC_BLOCK
