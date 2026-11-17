/* SPDX-License-Identifier: LGPL-2.1-or-later
 * MPEG-4 ALS decoder, copyright 2009 Thilo Borgmann. */
#include "als_decoder.h"

bool ff_vive_als_channel_map(uint64_t ctx, const uint8_t *src, size_t size, uint64_t at,
                             uint64_t channels, uint64_t width, uint64_t big,
                             uint64_t *next, uint64_t *allocated)
{
    ALSDecContext *d = (void *)(uintptr_t)ctx;
    ALSSpecificConfig *cfg = &d->sconf;
    uint64_t valid;
    *next = at;
    cfg->chan_pos = av_malloc_array(channels, sizeof(*cfg->chan_pos));
    *allocated = !!cfg->chan_pos;
    if (!cfg->chan_pos)
        return true;
    if (!vive_als_map(src, size, (uint8_t *)cfg->chan_pos, channels * sizeof(*cfg->chan_pos),
                      at, channels, width, big, next, &valid))
        return false;
    d->cs_switch = valid;
    if (!valid)
        av_log(d->avctx, AV_LOG_WARNING, "Invalid channel reordering.\n");
    return true;
}

static av_cold int read_specific_config(ALSDecContext *d)
{
    AVCodecContext *av = d->avctx;
    ALSSpecificConfig *s = &d->sconf;
    GetBitContext gb;
    MPEG4AudioConfig info = { 0 };
    uint8_t fields[88];
    uint64_t mask, reason;
    int ret = init_get_bits8(&gb, av->extradata, av->extradata_size);
    if (ret < 0)
        return ret;
    int start = avpriv_mpeg4audio_get_config2(&info, av->extradata, av->extradata_size, 1, av);
    if (start < 0 || !vive_als_config((uintptr_t)d, av->extradata, av->extradata_size,
                                      fields, sizeof(fields), start, info.channels, d->user_max_order,
                                      FF_SANE_NB_CHANNELS, HAVE_BIGENDIAN,
                                      !!(av->err_recognition & (AV_EF_CRCCHECK|AV_EF_CAREFUL)),
                                      &mask, &reason))
        return AVERROR_INVALIDDATA;
#define ALS_PROFILE_FIELD(I, F) s->F = AV_RL32(fields + 4 * (I))
    if (mask & 1) {
        av->sample_rate = info.sample_rate;
        if (av->ch_layout.nb_channels != info.channels) {
            av_channel_layout_uninit(&av->ch_layout);
            av->ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
            av->ch_layout.nb_channels = info.channels;
        }
        ALS_PROFILE_FIELD(0, samples);              ALS_PROFILE_FIELD(1, resolution);
        ALS_PROFILE_FIELD(2, floating);             ALS_PROFILE_FIELD(3, msb_first);
        ALS_PROFILE_FIELD(4, frame_length);         ALS_PROFILE_FIELD(5, ra_distance);
        ALS_PROFILE_FIELD(6, ra_flag);              ALS_PROFILE_FIELD(7, adapt_order);
        ALS_PROFILE_FIELD(8, coef_table);           ALS_PROFILE_FIELD(9, long_term_prediction);
        ALS_PROFILE_FIELD(10, max_order);           ALS_PROFILE_FIELD(11, block_switching);
        ALS_PROFILE_FIELD(12, bgmc);                ALS_PROFILE_FIELD(13, sb_part);
        ALS_PROFILE_FIELD(14, joint_stereo);        ALS_PROFILE_FIELD(15, mc_coding);
        ALS_PROFILE_FIELD(16, chan_config);         ALS_PROFILE_FIELD(17, chan_sort);
        ALS_PROFILE_FIELD(18, crc_enabled);         ALS_PROFILE_FIELD(19, rlslms);
    }
    if (mask & 2)
        d->cur_frame_length = s->frame_length;
    if (mask & 4)
        ALS_PROFILE_FIELD(20, chan_config_info);
#undef ALS_PROFILE_FIELD
    if (mask & 8) {
        d->crc_table = av_crc_get_table(AV_CRC_32_IEEE_LE);
        d->crc = UINT32_MAX;
        d->crc_org = AV_RL32(fields + 84);
    }
    switch (reason) {
    case 0: dprint_specific_config(d); return 0;
    case 2: av_log(av, AV_LOG_ERROR, "order %d exceeds specified max %d\n", s->max_order, d->user_max_order);
            return AVERROR_INVALIDDATA;
    case 3: avpriv_request_sample(av, "Huge number of channels"); return AVERROR_PATCHWELCOME;
    case 4: return AVERROR(ENOMEM);
    case 5: return AVERROR_PATCHWELCOME;
    default: return AVERROR_INVALIDDATA;
    }
}
