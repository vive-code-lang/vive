/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_gain.h"
#define USE_FIXED 0
#include "vive_aac_fp_contract.h"
#undef USE_FIXED
#include "libavutil/intfloat.h"

bool ff_vive_aac_alpha_native(uint64_t history, uint64_t symbol, uint64_t *result)
{
    float alpha = av_int2float((uint32_t)history);
    int val = 60 - (int)symbol;
    alpha += val * 0.1f;
    *result = av_float2int(alpha);
    return true;
}

static int vive_usac_offsets(AACDecContext *ac, SingleChannelElement *sce,
                             GetBitContext *gb, uint8_t global_gain)
{
    int start = get_bits_count(gb);
    int64_t cap = UNCHECKED_BITSTREAM_READER ? -1 : gb->size_in_bits_plus8;
    uint64_t end, invalid, gain;
    if (!vive_aac_usac_offsets(gb->buffer, (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
                               start, cap, (const uint8_t *)ff_vlc_scalefactors, sizeof(ff_vlc_scalefactors),
                               (uint8_t *)sce->sfo, sizeof(sce->sfo), sce->ics.num_window_groups * sce->ics.max_sfb,
                               HAVE_BIGENDIAN, global_gain, &end, &invalid, &gain))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gb, (int)end - start);
    if (invalid) {
        av_log(ac->avctx, AV_LOG_ERROR, "Scalefactor (%d) out of range.\n", (int)gain);
        return AVERROR_INVALIDDATA;
    }
    return 0;
}

static int vive_usac_complex(AACUsacStereo *us, ChannelElement *cpe, GetBitContext *gb,
                             int groups, int old_groups, int independent)
{
    const IndividualChannelStream *ics = &cpe->ch[0].ics;
    int start = get_bits_count(gb), fused = vive_aac_fp_contract();
    int64_t cap = UNCHECKED_BITSTREAM_READER ? -1 : gb->size_in_bits_plus8;
    uint64_t end, direction, complex, prev;
    if (fused < 0 || !vive_aac_usac_complex(gb->buffer, (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE,
            start, cap, (const uint8_t *)ff_vlc_scalefactors, sizeof(ff_vlc_scalefactors),
            us->pred_used, sizeof(us->pred_used), (uint8_t *)us->alpha_q_re, sizeof(us->alpha_q_re),
            (uint8_t *)us->alpha_q_im, sizeof(us->alpha_q_im), (const uint8_t *)us->prev_alpha_q_re,
            sizeof(us->prev_alpha_q_re), (const uint8_t *)us->prev_alpha_q_im, sizeof(us->prev_alpha_q_im),
            groups, cpe->max_sfb_ste, old_groups, ics->window_sequence[0] == EIGHT_SHORT_SEQUENCE &&
            ics->window_sequence[1] == EIGHT_SHORT_SEQUENCE, independent, HAVE_BIGENDIAN, fused,
            &end, &direction, &complex, &prev))
        return 0;
    skip_bits_long(gb, (int)end - start);
    us->pred_dir = direction;
    us->complex_coef = complex;
    us->use_prev_frame = prev;
    return 1;
}
