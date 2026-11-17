/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wmall.h"

static void revert_mclms(WmallDecodeCtx *s, int count)
{
    uint8_t predicted[4 * WMALL_MAX_CHANNELS];
    uint64_t next;
    unsigned coded = 0;
    for (int ch = 0; ch < s->num_channels; ++ch)
        coded |= !!s->is_channel_coded[ch] << ch;
    av_assert0(vive_wmall_mclms((uint8_t *)s->channel_residues, sizeof(s->channel_residues),
        (uint8_t *)s->mclms_coeffs, sizeof(s->mclms_coeffs),
        (uint8_t *)s->mclms_coeffs_cur, sizeof(s->mclms_coeffs_cur),
        (uint8_t *)s->mclms_prevvalues, sizeof(s->mclms_prevvalues),
        (uint8_t *)s->mclms_updates, sizeof(s->mclms_updates), predicted, sizeof(predicted),
        sizeof(s->channel_residues[0]), count, s->num_channels, s->mclms_order, s->mclms_scaling,
        s->mclms_recent, s->bits_per_sample, coded, HAVE_BIGENDIAN, &next));
    s->mclms_recent = next;
}

static void wmall_change_speed(WmallDecodeCtx *s, unsigned ch, int high)
{
    int speed = high ? 16 : 8;
    if (s->update_speed[ch] == speed)
        return;
    for (int i = s->cdlms_ttl[ch] - 1; i >= 0; --i) {
        av_assert0(vive_wmall_update_speed((uint8_t *)s->cdlms[ch][i].lms_updates,
            sizeof(s->cdlms[ch][i].lms_updates), s->cdlms[ch][i].order, s->cdlms[ch][i].recent,
            s->bV3RTM, high, HAVE_BIGENDIAN));
    }
    s->update_speed[ch] = speed;
}

static void wmall_cascade(WmallDecodeCtx *s, unsigned ch, unsigned start, unsigned end, unsigned wide)
{
    for (int i = s->cdlms_ttl[ch] - 1; i >= 0; --i) {
        uint64_t next;
        av_assert0(vive_wmall_cdlms_stage((uint8_t *)&s->channel_residues[ch][start], (end - start) * sizeof(int),
            (uint8_t *)s->cdlms[ch][i].coefs, sizeof(s->cdlms[ch][i].coefs),
            (uint8_t *)s->cdlms[ch][i].lms_prevvalues, sizeof(s->cdlms[ch][i].lms_prevvalues),
            (uint8_t *)s->cdlms[ch][i].lms_updates, sizeof(s->cdlms[ch][i].lms_updates),
            s->cdlms[ch][i].order, s->cdlms[ch][i].scaling, s->cdlms[ch][i].recent,
            s->bits_per_sample, s->update_speed[ch], wide, HAVE_BIGENDIAN, &next));
        s->cdlms[ch][i].recent = next;
    }
}

static void revert_inter_ch_decorr(WmallDecodeCtx *s, int count)
{
    if (s->num_channels == 2 && (s->is_channel_coded[0] || s->is_channel_coded[1]))
        av_assert0(vive_wmall_stereo((uint8_t *)s->channel_residues, sizeof(s->channel_residues),
                                     count, sizeof(s->channel_residues[0]), HAVE_BIGENDIAN));
}

static void revert_acfilter(WmallDecodeCtx *s, int count)
{
    for (int ch = 0; ch < s->num_channels; ++ch)
        av_assert0(vive_wmall_reconstruct_ac((uint8_t *)s->channel_residues[ch], sizeof(s->channel_residues[ch]),
            (uint8_t *)s->acfilter_prevvalues[ch], sizeof(s->acfilter_prevvalues[ch]),
            (const uint8_t *)s->acfilter_coeffs, sizeof(s->acfilter_coeffs),
            s->acfilter_order, s->acfilter_scaling, count, HAVE_BIGENDIAN));
}
