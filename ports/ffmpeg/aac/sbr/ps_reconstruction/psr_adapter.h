/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_ps_reconstruction.h>
#include "libavutil/avassert.h"

#if USE_FIXED
#define PSR(name) ff_psr_fixed_##name
#define PSR_ROOT(name) vive_aac_ps_##name##_fixed
#else
#define PSR(name) ff_psr_float_##name
#define PSR_ROOT(name) vive_aac_ps_##name##_float
#endif

typedef struct FFPSRFrame {
    PSContext *ps;
    INTFLOAT (*qmf[2])[38][64];
} FFPSRFrame;

static const struct {
    const uint8_t *data;
    size_t size;
} psr_maps[] = {
    { (const uint8_t *)ff_k_to_i_20, 71 },
    { (const uint8_t *)ff_k_to_i_34, PS_MAX_SSB },
};

bool PSR(filter_bank)(uint64_t handle, uint8_t *dst, size_t dst_size,
                      const uint8_t *src, size_t src_size,
                      uint64_t filter, uint64_t stride, uint64_t count)
{
    PSDSPContext *dsp = (PSDSPContext *)(uintptr_t)handle;
    const INTFLOAT (*const banks[])[8][2] = { f20_0_8, f34_0_12, f34_1_8, f34_2_4 };
    dsp->hybrid_analysis((INTFLOAT (*)[2])dst, (INTFLOAT (*)[2])src, banks[filter], stride, count);
    return true;
}

bool PSR(interleave)(uint64_t handle, uint8_t *bands, size_t band_size,
                     const uint8_t *qmf, size_t qmf_size,
                     uint64_t first, uint64_t channel, uint64_t slots)
{
    PSDSPContext *dsp = (PSDSPContext *)(uintptr_t)handle;
    dsp->hybrid_analysis_ileave((INTFLOAT (*)[32][2])bands + first,
                                (INTFLOAT (*)[38][64])qmf, channel, slots);
    return true;
}

bool PSR(deinterleave)(uint64_t handle, uint8_t *qmf, size_t qmf_size,
                       const uint8_t *bands, size_t band_size,
                       uint64_t first, uint64_t channel, uint64_t slots)
{
    PSDSPContext *dsp = (PSDSPContext *)(uintptr_t)handle;
    dsp->hybrid_synthesis_deint((INTFLOAT (*)[38][64])qmf,
                                (INTFLOAT (*)[32][2])bands + first, channel, slots);
    return true;
}

bool PSR(clear_delay)(uint64_t handle, uint64_t first, uint64_t count, uint64_t allpass)
{
    PSContext *ps = ((FFPSRFrame *)(uintptr_t)handle)->ps;
    if (allpass)
        memset(ps->ap_delay + first, 0, count * sizeof(ps->ap_delay[0]));
    else
        memset(ps->delay + first, 0, count * sizeof(ps->delay[0]));
    return true;
}

bool PSR(analyze)(uint64_t handle)
{
    FFPSRFrame *frame = (FFPSRFrame *)(uintptr_t)handle;
    PSContext *ps = frame->ps;
    LOCAL_ALIGNED_16(INTFLOAT, temp, [8], [2]);
    return PSR_ROOT(hybrid_analysis)((uintptr_t)&ps->dsp,
        (uint8_t *)ps->Lbuf, sizeof(ps->Lbuf), (uint8_t *)ps->in_buf, sizeof(ps->in_buf),
        (uint8_t *)temp, 8 * 2 * sizeof(INTFLOAT), (const uint8_t *)frame->qmf[0],
        2 * sizeof(*frame->qmf[0]), (const uint8_t *)g1_Q2, sizeof(g1_Q2),
        ps->common.is34bands, PS_QMF_TIME_SLOTS, HAVE_BIGENDIAN);
}

bool PSR(squares)(uint64_t handle, uint8_t *power, size_t power_size,
                  const uint8_t *input, size_t input_size)
{
    PSDSPContext *dsp = (PSDSPContext *)(uintptr_t)handle;
    dsp->add_squares((INTFLOAT *)power, (const INTFLOAT (*)[2])input, power_size / sizeof(INTFLOAT));
    return true;
}

bool PSR(allpass)(uint64_t handle, uint8_t *output, size_t output_size,
                  const uint8_t *delay, size_t delay_size, uint8_t *stages, size_t stage_size,
                  const uint8_t *gain, size_t gain_size, uint64_t wide, uint64_t band, uint64_t slope)
{
    PSDSPContext *dsp = (PSDSPContext *)(uintptr_t)handle;
    uint32_t bits = slope;
    INTFLOAT decay;
    memcpy(&decay, &bits, sizeof(decay));
    dsp->decorrelate((INTFLOAT (*)[2])output, (INTFLOAT (*)[2])delay,
                     (INTFLOAT (*)[PS_QMF_TIME_SLOTS + PS_MAX_AP_DELAY][2])stages,
                     phi_fract[wide][band], (const INTFLOAT (*)[2])Q_fract_allpass[wide][band],
                     (const INTFLOAT *)gain, decay, gain_size / sizeof(INTFLOAT));
    return true;
}

bool PSR(delay_filter)(uint64_t handle, uint8_t *output, size_t output_size,
                       const uint8_t *delay, size_t delay_size, const uint8_t *gain, size_t gain_size)
{
    PSDSPContext *dsp = (PSDSPContext *)(uintptr_t)handle;
    dsp->mul_pair_single((INTFLOAT (*)[2])output, (INTFLOAT (*)[2])delay,
                         (INTFLOAT *)gain, gain_size / sizeof(INTFLOAT));
    return true;
}

#define PSR_INPUT(field) (const uint8_t *)(field), sizeof(field)
#define PSR_BUFFER(field) (uint8_t *)(field), sizeof(field)
bool PSR(decorrelate)(uint64_t handle)
{
    PSContext *ps = ((FFPSRFrame *)(uintptr_t)handle)->ps;
    int wide = ps->common.is34bands;
    LOCAL_ALIGNED_16(INTFLOAT, power, [34], [PS_QMF_TIME_SLOTS]);
    LOCAL_ALIGNED_16(INTFLOAT, gain, [34], [PS_QMF_TIME_SLOTS]);
    return PSR_ROOT(decorrelation)((uintptr_t)&ps->dsp,
        (const uint8_t *)ps->Lbuf, sizeof(ps->Lbuf),
        psr_maps[wide].data, psr_maps[wide].size,
        PSR_BUFFER(ps->Rbuf), PSR_BUFFER(ps->delay), PSR_BUFFER(ps->ap_delay),
        PSR_BUFFER(ps->peak_decay_nrg), PSR_BUFFER(ps->power_smooth), PSR_BUFFER(ps->peak_decay_diff_smooth),
        (uint8_t *)power, 34 * sizeof(*power), (uint8_t *)gain, 34 * sizeof(*gain),
        wide, wide != ps->common.is34bands_old, HAVE_BIGENDIAN);
}
#include <psr_stereo_adapter.h>
#undef PSR_INPUT
#undef PSR_BUFFER

bool PSR(synthesize)(uint64_t handle, uint64_t right)
{
    FFPSRFrame *frame = (FFPSRFrame *)(uintptr_t)handle;
    PSContext *ps = frame->ps;
    return PSR_ROOT(hybrid_synthesis)((uintptr_t)&ps->dsp, (uint8_t *)frame->qmf[right],
        2 * sizeof(*frame->qmf[right]), (const uint8_t *)(right ? ps->Rbuf : ps->Lbuf),
        sizeof(ps->Lbuf), ps->common.is34bands, PS_QMF_TIME_SLOTS, HAVE_BIGENDIAN);
}

int AAC_RENAME(ff_ps_apply)(PSContext *ps, INTFLOAT L[2][38][64], INTFLOAT R[2][38][64], int top)
{
    FFPSRFrame frame = { ps, { L, R } };
    av_assert0(PSR_ROOT(apply)((uintptr_t)&frame, ps->common.is34bands, top));
    return 0;
}
#undef PSR
#undef PSR_ROOT

#if !CONFIG_HARDCODED_TABLES
#if USE_FIXED
#include <psr_tables_fixed_adapter.h>
#else
#include <psr_tables_float_adapter.h>
#endif
#endif
