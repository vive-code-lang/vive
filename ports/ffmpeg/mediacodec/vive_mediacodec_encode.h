/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mediacodec_ids.h>

static int android_encoder_options(AVCodecContext *ctx, FFAMediaFormat *format)
{
    MediaCodecEncContext *s = ctx->priv_data;
    uint64_t device = (uintptr_t)format, fps, interval, pts, flags;
    const int32_t bounds[] = { s->qp_i_min, s->qp_p_min, s->qp_b_min, s->qp_i_max, s->qp_p_max, s->qp_b_max };
    int profile = ff_AMediaCodecProfile_getProfileFromAVCodecContext(ctx);
    av_assert0(vive_media_codec_rate(device, ctx->bit_rate, s->bitrate_mode, BITRATE_MODE_CQ, ctx->global_quality));
    av_assert0(vive_media_codec_quantizers(device, ctx->qmin, ctx->qmax, (const uint8_t *)bounds, sizeof(bounds), HAVE_BIGENDIAN));
    av_assert0(vive_media_codec_timing(device, ctx->framerate.num, ctx->framerate.den, ctx->gop_size, profile,
               s->level, ctx->max_b_frames, ctx->strict_std_compliance, FF_COMPLIANCE_EXPERIMENTAL, s->pts_as_dts,
               s->operating_rate, &fps, &interval, &pts, &flags));
    s->fps = (int)fps;
    s->pts_as_dts = (int)pts;
    if (flags & 1) av_log(ctx, AV_LOG_INFO, "Use %d as the default MediaFormat frame-rate\n", s->fps);
    if (flags & 2)
        av_log(ctx, AV_LOG_INFO, "Use %d as the default MediaFormat i-frame-interval, please set gop_size properly (>= fps)\n", (int)interval);
    else
        av_log(ctx, AV_LOG_DEBUG, "Set i-frame-interval to %d\n", (int)interval);
    if (profile > 0) av_log(ctx, AV_LOG_DEBUG, "set profile to 0x%x\n", profile);
    if (s->level > 0) av_log(ctx, AV_LOG_DEBUG, "set level to 0x%x\n", s->level);
    if (flags & 4) {
        av_log(ctx, AV_LOG_ERROR, "Enabling B frames will produce packets with no DTS. Use -strict experimental to use it anyway.\n");
        return AVERROR(EINVAL);
    }
    return 0;
}

static int android_packetize(AVCodecContext *ctx, AVPacket *packet, const uint8_t *data, size_t size)
{
    MediaCodecEncContext *s = ctx->priv_data;
    uint64_t bytes, side_size;
    uint8_t *side = NULL;
    av_assert0(vive_media_codec_packet_size(ctx->codec_id, AV_CODEC_ID_VP9, s->extradata_size, size, &bytes, &side_size));
    int ret = ff_get_encode_buffer(ctx, packet, bytes, 0);
    if (ret < 0)
        return ret;
    if (side_size) {
        side = av_packet_new_side_data(packet, AV_PKT_DATA_NEW_EXTRADATA, side_size);
        if (!side) {
            av_packet_unref(packet);
            return AVERROR(ENOMEM);
        }
    }
    av_assert0(vive_media_codec_packet_copy(s->extradata, s->extradata_size, data, size, packet->data, bytes, side, side_size));
    return 0;
}
