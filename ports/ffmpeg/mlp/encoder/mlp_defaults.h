/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void clear_decoding_params(DecodingParams *dp)
{
    av_assert0(vive_mlp_reset_block((uint8_t *)dp, sizeof(*dp),
        offsetof(DecodingParams, max_order), sizeof(dp->max_order),
        offsetof(DecodingParams, param_presence_flags)));
}

static void clear_channel_params(ChannelParams *cp, int count)
{
    av_assert0(vive_mlp_reset_channels((uint8_t *)cp, count * sizeof(*cp), sizeof(*cp),
        offsetof(ChannelParams, filter_params), sizeof(cp->filter_params), offsetof(ChannelParams, huff_offset),
        offsetof(ChannelParams, codebook), offsetof(ChannelParams, huff_lsbs)));
}

static void default_decoding_params(MLPEncodeContext *c, DecodingParams *dp)
{
    clear_decoding_params(dp);
}
