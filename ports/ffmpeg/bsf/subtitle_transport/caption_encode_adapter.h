/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_subtitle_transport.h>

static av_cold int ff_eia608_to_smpte436m_init(AVBSFContext *ctx)
{
    EIA608ToSMPTE436MContext *s = ctx->priv_data;
    uint64_t rate, reason;
    s->wrapping_type = s->wrapping_type_opt;
    s->sample_coding = s->sample_coding_opt;
    if (!vive_caption_rate(s->sample_coding, s->cdp_frame_rate.num, s->cdp_frame_rate.den,
                           &rate, &reason) || reason == 1)
        return AVERROR_INVALIDDATA;
    if (reason == 2) {
        av_log(ctx, AV_LOG_ERROR,
               "encoding an ANC packet using the 10-bit SMPTE 436M sample coding isn't implemented.\n");
        return AVERROR_PATCHWELCOME;
    }
    ctx->par_out->codec_type = AVMEDIA_TYPE_DATA;
    ctx->par_out->codec_id = AV_CODEC_ID_SMPTE_436M_ANC;
    if (reason == 3) {
        av_log(ctx, AV_LOG_FATAL, "cdp_frame_rate not supported: %d/%d\n",
               s->cdp_frame_rate.num, s->cdp_frame_rate.den);
        return AVERROR(EINVAL);
    }
    s->cdp_frame_rate_byte = rate;
    return 0;
}

static int ff_eia608_to_smpte436m_filter(AVBSFContext *ctx, AVPacket *out)
{
    EIA608ToSMPTE436MContext *s = ctx->priv_data;
    AVPacket *in;
    uint64_t count, size, next, truncated;
    int ret = ff_bsf_get_packet(ctx, &in);
    if (ret < 0)
        return ret;
    unsigned seq = s->cdp_sequence_cntr;
    if (!vive_caption_layout(in->size, seq, &count, &size, &next, &truncated)) {
        ret = AVERROR_INVALIDDATA;
        goto done;
    }
    if (truncated)
        av_log(ctx, AV_LOG_ERROR,
               "cc_count (%d) is bigger than the maximum supported (%d), truncating captions packet\n",
               in->size / 3, (int)count);
    s->cdp_sequence_cntr = next;
    ret = av_new_packet(out, size);
    if (ret >= 0)
        ret = av_packet_copy_props(out, in);
    if (ret >= 0 && !vive_caption_encode(in->data, in->size, out->data, out->size, count,
                                         s->line_number, s->wrapping_type, s->sample_coding,
                                         s->cdp_frame_rate_byte, seq))
        ret = AVERROR_INVALIDDATA;
done:
    if (ret < 0)
        av_packet_unref(out);
    av_packet_free(&in);
    return ret;
}
