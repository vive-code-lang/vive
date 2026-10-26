/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_FLAC_ENCODE_ADAPTER_H
#define VIVE_FFMPEG_FLAC_ENCODE_ADAPTER_H
#include "flac_encode_vive.h"

/* Test options before flac_encode_init turns upstream's defaults into an
   explicit LPC/Rice strategy. An explicit non-default setting selects FFmpeg. */
static int vive_flac_default_profile(FlacEncodeContext *s)
{
    AVCodecContext *ctx = s->avctx;
    const AVOption *opt = NULL;
    if (HAVE_BIGENDIAN || ctx->sample_fmt != AV_SAMPLE_FMT_S16 ||
        ctx->ch_layout.nb_channels > 2 || ctx->compression_level >= 0)
        return 0;
    while ((opt = av_opt_next(s, opt)))
        if (av_opt_is_set_to_default(s, opt) <= 0)
            return 0;
    return 1;
}

static int vive_flac_encode_packet(FlacEncodeContext *s, AVPacket *pkt, const AVFrame *frame)
{
    size_t size = (size_t)frame->nb_samples * s->channels * sizeof(int16_t);
    uint64_t pcm_bytes, frame_bytes;
    int ret = ff_get_encode_buffer(s->avctx, pkt, s->max_framesize, 0);
    if (ret < 0)
        return ret;
    if (!vive_flac_encode_frame(frame->extended_data[0], size, pkt->data, pkt->size,
                                s->channels, s->samplerate, frame->nb_samples, s->frame_count,
                                &pcm_bytes, &frame_bytes))
        return AVERROR_INVALIDDATA;
    if (pcm_bytes != size || frame_bytes < FLAC_MIN_FRAME_SIZE || frame_bytes > (uint64_t)pkt->size)
        return AVERROR_EXTERNAL;
    return (int)frame_bytes;
}
#endif
