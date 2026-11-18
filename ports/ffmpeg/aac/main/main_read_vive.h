/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_main.h"

bool ff_aac_syntax_bits(uint64_t reader, uint64_t width, uint64_t *value)
{
    *value = get_bits((GetBitContext *)(uintptr_t)reader, width);
    return true;
}

static int vive_read_main_prediction(AACDecContext *ac, IndividualChannelStream *ics, GetBitContext *gb)
{
    uint64_t group, invalid;
    if (!vive_aac_main_read((uintptr_t)gb, ac->oc[1].m4ac.sampling_index, ics->max_sfb,
                            ics->predictor_reset_group, ics->prediction_used, sizeof(ics->prediction_used),
                            &group, &invalid))
        return AVERROR_INVALIDDATA;
    ics->predictor_reset_group = group;
    if (invalid)
        av_log(ac->avctx, AV_LOG_ERROR, "Invalid Predictor Reset Group.\n");
    return invalid ? AVERROR_INVALIDDATA : 0;
}
