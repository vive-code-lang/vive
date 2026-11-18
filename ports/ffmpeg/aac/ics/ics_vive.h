/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_ics.h"

typedef struct {
    AACDecContext *ac;
    IndividualChannelStream *channel;
    GetBitContext *bits;
    int sampling_index;
} AACWindowInfo;

static AACWindowInfo *aac_window_info(uint64_t job)
{
    return (AACWindowInfo *)(uintptr_t)job;
}

static const struct {
    const uint16_t *const *offsets;
    const uint8_t *bands, *tns;
} vive_ics_tables[] = {
    { ff_swb_offset_1024, ff_aac_num_swb_1024, ff_tns_max_bands_1024 },
    { ff_swb_offset_128,  ff_aac_num_swb_128,  ff_tns_max_bands_128  },
    { ff_swb_offset_960,  ff_aac_num_swb_960,  ff_tns_max_bands_1024 },
    { ff_swb_offset_120,  ff_aac_num_swb_120,  ff_tns_max_bands_128  },
    { ff_swb_offset_512,  ff_aac_num_swb_512,  ff_tns_max_bands_512  },
    { ff_swb_offset_480,  ff_aac_num_swb_480,  ff_tns_max_bands_480  },
};

bool ff_aac_info_get(uint64_t job, uint64_t width, uint64_t *value)
{
    *value = get_bits(aac_window_info(job)->bits, width);
    return true;
}

bool ff_aac_info_note(uint64_t job, uint64_t code)
{
    AACWindowInfo *s = aac_window_info(job);
    AVCodecContext *avctx = s->ac->avctx;
    switch (code) {
    case 0: av_log(avctx, AV_LOG_ERROR, "Reserved bit set.\n"); break;
    case 1: av_log(avctx, AV_LOG_ERROR, "AAC LD is only defined for ONLY_LONG_SEQUENCE but "
                   "window sequence %d found.\n", s->channel->window_sequence[0]); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "Prediction is not allowed in AAC-LC.\n"); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "LTP in ER AAC LD not yet implemented.\n"); break;
    case 4: av_log(avctx, AV_LOG_ERROR, "Number of scalefactor bands in group (%d) exceeds "
                   "limit (%d).\n", s->channel->max_sfb, s->channel->num_swb); break;
    }
    return true;
}

bool ff_aac_info_strict(uint64_t job, uint64_t *enabled)
{
    *enabled = aac_window_info(job)->ac->avctx->err_recognition & AV_EF_BITSTREAM;
    return true;
}

bool ff_aac_info_sequence(uint64_t job, uint64_t value)
{
    IndividualChannelStream *ch = aac_window_info(job)->channel;
    ch->window_sequence[1] = ch->window_sequence[0];
    ch->window_sequence[0] = value;
    return true;
}

bool ff_aac_info_reset_sequence(uint64_t job)
{
    aac_window_info(job)->channel->window_sequence[0] = ONLY_LONG_SEQUENCE;
    return true;
}

bool ff_aac_info_shape(uint64_t job, uint64_t value)
{
    IndividualChannelStream *ch = aac_window_info(job)->channel;
    ch->use_kb_window[1] = ch->use_kb_window[0];
    ch->use_kb_window[0] = value;
    return true;
}

bool ff_aac_info_state(uint64_t job, uint64_t *seq, uint64_t *short_frame, uint64_t *groups, uint64_t *pred)
{
    AACWindowInfo *s = aac_window_info(job);
    *seq = s->channel->window_sequence[0];
    *short_frame = s->ac->oc[1].m4ac.frame_length_short;
    *groups = (uint32_t)s->channel->num_window_groups;
    *pred = s->channel->predictor_present;
    return true;
}

bool ff_aac_info_geometry(uint64_t job, uint64_t prior, uint64_t groups, uint64_t bands,
                          uint64_t windows, uint64_t table, uint64_t *size, uint64_t *offsets)
{
    AACWindowInfo *s = aac_window_info(job);
    IndividualChannelStream *ch = s->channel;
    int index = s->sampling_index;
    ch->prev_num_window_groups = prior;
    ch->num_window_groups = groups;
    ch->max_sfb = bands;
    ch->num_windows = windows;
    ch->swb_offset = vive_ics_tables[table].offsets[index];
    ch->num_swb = vive_ics_tables[table].bands[index];
    ch->tns_max_bands = vive_ics_tables[table].tns[index];
    *size = ch->num_swb;
    *offsets = ch->swb_offset != NULL;
    return true;
}

bool ff_aac_info_predictor(uint64_t job, uint64_t present, uint64_t reset)
{
    IndividualChannelStream *ch = aac_window_info(job)->channel;
    ch->predictor_present = present;
    if (reset)
        ch->predictor_reset_group = 0;
    return true;
}

bool ff_aac_info_main_prediction(uint64_t job)
{
    AACWindowInfo *s = aac_window_info(job);
    return decode_prediction(s->ac, s->channel, s->bits) == 0;
}

bool ff_aac_info_ltp_flag(uint64_t job, uint64_t present)
{
    aac_window_info(job)->channel->ltp.present = present;
    return true;
}

bool ff_aac_info_ltp_read(uint64_t job)
{
    AACWindowInfo *s = aac_window_info(job);
    decode_ltp(s->ac, &s->channel->ltp, s->bits, s->channel->max_sfb);
    return true;
}

bool ff_aac_info_limits(uint64_t job, uint64_t *bands, uint64_t *available)
{
    IndividualChannelStream *ch = aac_window_info(job)->channel;
    *bands = ch->max_sfb;
    *available = (int64_t)ch->num_swb;
    return true;
}

bool ff_aac_info_clear_bands(uint64_t job)
{
    aac_window_info(job)->channel->max_sfb = 0;
    return true;
}

static int vive_ics_decode(AACDecContext *ac, IndividualChannelStream *ch, GetBitContext *gb,
                           int aot, int sampling_index)
{
    AACWindowInfo job = { ac, ch, gb, sampling_index };
    const int errors[] = { 0, AVERROR_INVALIDDATA, AVERROR_BUG, AVERROR_PATCHWELCOME };
    uint64_t result;
    return vive_aac_ics_decode((uintptr_t)&job, aot, ch->group_len, sizeof(ch->group_len),
                               &result) ? errors[result] : AVERROR_INVALIDDATA;
}
