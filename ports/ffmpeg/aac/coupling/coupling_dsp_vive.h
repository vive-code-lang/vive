/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "coupling_read_vive.h"
#include "libavutil/intfloat.h"

#if USE_FIXED
#define VIVE_NO_LTP_COUPLING ff_aac_fixed_cce_unsupported
#else
#define VIVE_NO_LTP_COUPLING ff_aac_float_cce_unsupported

bool ff_aac_cce_vector(uint64_t ref, uint8_t *dst, size_t length,
                       const uint8_t *src, size_t src_size, uint64_t gain)
{
    AACDecContext *ac = (AACDecContext *)(uintptr_t)ref;
    ac->fdsp->vector_fmac_scalar((float *)dst, (const float *)src, av_int2float(gain), length / sizeof(float));
    return true;
}
#endif

bool VIVE_NO_LTP_COUPLING(uint64_t ref)
{
    AACDecContext *ac = (AACDecContext *)(uintptr_t)ref;
    av_log(ac->avctx, AV_LOG_ERROR, "Dependent coupling is not supported together with LTP\n");
    return true;
}
#undef VIVE_NO_LTP_COUPLING

static void AAC_RENAME(apply_dependent_coupling)(AACDecContext *ac, SingleChannelElement *target,
                                                 ChannelElement *cce, int index)
{
    SingleChannelElement *source = &cce->ch[0];
    IndividualChannelStream *ics = &source->ics;
#define CCE_VIEW(field) (uint8_t *)(field), sizeof(field)
    AAC_RENAME(vive_aac_cce_dependent)((uintptr_t)ac, CCE_VIEW(target->AAC_RENAME(coeffs)),
            CCE_VIEW(source->AAC_RENAME(coeffs)), (const uint8_t *)ics->swb_offset,
            (ics->num_swb + 1) * sizeof(*ics->swb_offset), CCE_VIEW(ics->group_len),
            CCE_VIEW(source->band_type), CCE_VIEW(cce->coup.gain[index]), ics->num_window_groups,
            ics->max_sfb, sizeof(source->band_type[0]), HAVE_BIGENDIAN, ac->oc[1].m4ac.object_type == AOT_AAC_LTP);
#undef CCE_VIEW
}

static void AAC_RENAME(apply_independent_coupling)(AACDecContext *ac, SingleChannelElement *target,
                                                   ChannelElement *cce, int index)
{
    size_t bytes = (1024u << (ac->oc[1].m4ac.sbr == 1)) * sizeof(INTFLOAT);
    AAC_RENAME(vive_aac_cce_output)((uintptr_t)ac, (uint8_t *)target->AAC_RENAME(output), bytes,
            (const uint8_t *)cce->ch[0].AAC_RENAME(output), bytes,
            av_float2int(cce->coup.gain[index][0]), HAVE_BIGENDIAN);
}
