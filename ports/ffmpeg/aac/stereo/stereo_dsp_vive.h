/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_stereo.h"
#include "libavutil/intfloat.h"

#if USE_FIXED
bool ff_aac_stereo_overflow(uint64_t handle)
{
    AACDecContext *ac = (AACDecContext *)(uintptr_t)handle;
    av_log(ac->avctx, AV_LOG_ERROR, "Overflow in subband_scale()\n");
    return true;
}
#else
bool ff_aac_stereo_butterfly(uint64_t handle, uint8_t *left, size_t n, uint8_t *right, size_t right_size)
{
    AACDecContext *ac = (AACDecContext *)(uintptr_t)handle;
    ac->fdsp->butterflies_float((float *)left, (float *)right, n / sizeof(float));
    return true;
}
bool ff_aac_stereo_scaled_copy(uint64_t handle, const uint8_t *left, size_t n, uint8_t *right,
                               size_t right_size, uint64_t scale)
{
    AACDecContext *ac = (AACDecContext *)(uintptr_t)handle;
    ac->fdsp->vector_fmul_scalar((float *)right, (const float *)left, av_int2float(scale), n / sizeof(float));
    return true;
}
#endif

static bool AAC_RENAME(vive_stereo)(AACDecContext *ac, ChannelElement *cpe, int intensity, int present)
{
    SingleChannelElement *left = &cpe->ch[0], *right = &cpe->ch[1];
    IndividualChannelStream *ics = intensity ? &right->ics : &left->ics;
    int bands = intensity ? ics->max_sfb : cpe->max_sfb_ste;
#define STEREO_VIEW(field) (uint8_t *)(field), sizeof(field)
    return AAC_RENAME(vive_aac_stereo_apply)((uintptr_t)ac, STEREO_VIEW(left->AAC_RENAME(coeffs)),
            STEREO_VIEW(right->AAC_RENAME(coeffs)), (const uint8_t *)ics->swb_offset,
            (ics->num_swb + 1) * sizeof(*ics->swb_offset), STEREO_VIEW(ics->group_len),
            STEREO_VIEW(cpe->ms_mask), STEREO_VIEW(left->band_type), STEREO_VIEW(right->band_type),
            STEREO_VIEW(right->AAC_RENAME(sf)), ics->num_window_groups, bands, sizeof(left->band_type[0]),
            intensity, present, HAVE_BIGENDIAN);
#undef STEREO_VIEW
}
