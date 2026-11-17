/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_ics.h"

/* The original spectral users keep their pointer into the static FFmpeg table. */
static const struct {
    const uint16_t * const *offsets;
    const uint8_t *bands, *tns;
} vive_ics_tables[] = {
    {ff_swb_offset_1024,ff_aac_num_swb_1024,ff_tns_max_bands_1024},
    {ff_swb_offset_128, ff_aac_num_swb_128, ff_tns_max_bands_128},
    {ff_swb_offset_960, ff_aac_num_swb_960, ff_tns_max_bands_1024},
    {ff_swb_offset_120, ff_aac_num_swb_120, ff_tns_max_bands_128},
    {ff_swb_offset_512, ff_aac_num_swb_512, ff_tns_max_bands_512},
    {ff_swb_offset_480, ff_aac_num_swb_480, ff_tns_max_bands_480},
};

#define VIVE_ICS_BITS(gb) (gb)->buffer, ((gb)->size_in_bits+7)/8+AV_INPUT_BUFFER_PADDING_SIZE, \
                          get_bits_count(gb), UNCHECKED_BITSTREAM_READER ? UINT64_MAX : (gb)->size_in_bits_plus8

static int vive_ics_decode(AACDecContext *ac, IndividualChannelStream *ics, GetBitContext *gb,
                           int aot, int sampling_index)
{
    uint64_t end, action, sequence, shape, previous, groups, bands, windows, table, present, limit;
    int resumed = 0, ret = AVERROR_INVALIDDATA;

    for (;;) {
        if (!vive_aac_ics_window(VIVE_ICS_BITS(gb), aot, ac->oc[1].m4ac.frame_length_short,
                ics->window_sequence[0], ics->use_kb_window[0], (uint32_t)ics->num_window_groups,
                ics->group_len, sizeof(ics->group_len), resumed,
                &end,&action,&sequence,&shape,&previous,&groups,&bands,&windows,&table))
            return AVERROR_INVALIDDATA;
        gb->index = end;
        if (action != VIVE_ICS_RESERVED)
            break;
        av_log(ac->avctx, AV_LOG_ERROR, "Reserved bit set.\n");
        if (ac->avctx->err_recognition & AV_EF_BITSTREAM)
            return AVERROR_INVALIDDATA;
        resumed = 1;
    }
    if (aot != AOT_ER_AAC_ELD) {
        ics->window_sequence[1] = ics->window_sequence[0];
        ics->window_sequence[0] = sequence;
        if (action == VIVE_ICS_LD_WINDOW) {
            av_log(ac->avctx, AV_LOG_ERROR, "AAC LD is only defined for ONLY_LONG_SEQUENCE but "
                   "window sequence %d found.\n", ics->window_sequence[0]);
            ics->window_sequence[0] = ONLY_LONG_SEQUENCE;
            return AVERROR_INVALIDDATA;
        }
        ics->use_kb_window[1] = ics->use_kb_window[0];
        ics->use_kb_window[0] = shape;
    }
    ics->prev_num_window_groups = previous;
    ics->num_window_groups = groups;
    ics->num_windows = windows;
    ics->max_sfb = bands;
    ics->swb_offset = vive_ics_tables[table].offsets[sampling_index];
    ics->num_swb = vive_ics_tables[table].bands[sampling_index];
    ics->tns_max_bands = vive_ics_tables[table].tns[sampling_index];

    if (!vive_aac_ics_prediction(VIVE_ICS_BITS(gb),aot,sequence,ics->num_swb,
                                 ics->swb_offset!=NULL,ics->predictor_present,&end,&action,&present))
        goto fail;
    gb->index = end;
    if (action == VIVE_ICS_MISSING_TABLE) {
        ret = AVERROR_BUG;
        goto fail;
    }
    ics->predictor_present = present;
    if (sequence != EIGHT_SHORT_SEQUENCE && aot != AOT_ER_AAC_ELD)
        ics->predictor_reset_group = 0;
    switch (action) {
    case VIVE_ICS_MAIN:
        if (decode_prediction(ac,ics,gb))
            goto fail;
        break;
    case VIVE_ICS_LC_PREDICTION:
        av_log(ac->avctx, AV_LOG_ERROR, "Prediction is not allowed in AAC-LC.\n");
        goto fail;
    case VIVE_ICS_LD_PREDICTION:
        av_log(ac->avctx, AV_LOG_ERROR, "LTP in ER AAC LD not yet implemented.\n");
        ret = AVERROR_PATCHWELCOME;
        goto fail;
    case VIVE_ICS_NO_LTP:
    case VIVE_ICS_LTP:
        ics->ltp.present = action == VIVE_ICS_LTP;
        if (ics->ltp.present)
            decode_ltp(ac,&ics->ltp,gb,ics->max_sfb);
        break;
    }
    if (!vive_aac_ics_limit(ics->max_sfb,(uint32_t)ics->num_swb,&limit))
        goto fail;
    if (limit) {
        av_log(ac->avctx, AV_LOG_ERROR, "Number of scalefactor bands in group (%d) "
               "exceeds limit (%d).\n", ics->max_sfb, ics->num_swb);
        goto fail;
    }
    return 0;
fail:
    ics->max_sfb = 0;
    return ret;
}
#undef VIVE_ICS_BITS
