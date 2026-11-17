/* SPDX-License-Identifier: LGPL-2.1-or-later
 * MLP/TrueHD stream headers from FFmpeg, Copyright (c) 2007-2008 Ian Caulfield. */
#include "mlp_common.h"

int ff_mlp_read_major_sync(void *log, MLPHeaderInfo *mh, GetBitContext *gb)
{
    uint8_t fields[23 * 8];
    uint64_t bits, reason;
    av_assert1(get_bits_count(gb) == 0);
    if (!vive_mlp_major(gb->buffer, gb->size_in_bits >> 3, fields, sizeof(fields), &bits, &reason))
        return AVERROR_INVALIDDATA;
    if (bits)
        skip_bits_long(gb, bits);
    if (reason == 1) {
        av_log(log, AV_LOG_ERROR, "packet too short, unable to read major sync\n");
        return -1;
    }
    if (reason == 2)
        av_log(log, AV_LOG_ERROR, "major sync info header checksum error\n");
    if (bits < 32)
        return AVERROR_INVALIDDATA;
#define FIELD(n) AV_RL64(fields + 8 * (n))
    mh->stream_type = FIELD(0);
    mh->header_size = FIELD(1);
    if (reason)
        return AVERROR_INVALIDDATA;
    mh->group1_bits = FIELD(2);
    mh->group2_bits = FIELD(3);
    mh->group1_samplerate = FIELD(4);
    mh->group2_samplerate = FIELD(5);
    mh->channel_arrangement = FIELD(6);
    if (mh->stream_type == 0xbb) {
        mh->channels_mlp = FIELD(10);
        mh->channel_layout_mlp = FIELD(13);
    } else {
        mh->channel_modifier_thd_stream0 = FIELD(7);
        mh->channel_modifier_thd_stream1 = FIELD(8);
        mh->channel_modifier_thd_stream2 = FIELD(9);
        mh->channels_thd_stream1 = FIELD(11);
        mh->channels_thd_stream2 = FIELD(12);
        mh->channel_layout_thd_stream1 = FIELD(14);
        mh->channel_layout_thd_stream2 = FIELD(15);
    }
    mh->access_unit_size = FIELD(16);
    mh->access_unit_size_pow2 = FIELD(17);
    mh->is_vbr = FIELD(18);
    mh->peak_bitrate = FIELD(19);
    mh->num_substreams = FIELD(20);
    mh->extended_substream_info = FIELD(21);
    mh->substream_info = FIELD(22);
#undef FIELD
    return 0;
}
