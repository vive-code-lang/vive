/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_FLAC_ENCODE_ADAPTER_H
#define VIVE_FFMPEG_FLAC_ENCODE_ADAPTER_H
#include "flac_encode_vive.h"

/* Test options before flac_encode_init turns upstream's defaults into an
   explicit LPC/Rice strategy. The checked encoder also supports ch_mode. */
static int vive_flac_default_profile(FlacEncodeContext *s)
{
    AVCodecContext *ctx = s->avctx;
    const AVOption *opt = NULL;
    if (ctx->compression_level >= 0)
        return 0;
    while ((opt = av_opt_next(s, opt)))
        if (strcmp(opt->name, "ch_mode") && av_opt_is_set_to_default(s, opt) <= 0)
            return 0;
    return 1;
}

static int vive_flac_encode_packet(FlacEncodeContext *s, AVPacket *pkt, const AVFrame *frame)
{
    static const uint8_t assignments[] = { 1, 8, 9, 10 };
    int bits = s->avctx->bits_per_raw_sample;
    size_t lanes = (size_t)frame->nb_samples * s->channels;
    size_t size = lanes * (bits / 8);
    size_t native_size = lanes * av_get_bytes_per_sample(frame->format);
    const uint8_t *pcm = frame->extended_data[0];
    AVBufferRef *owner = av_frame_get_plane_buffer(frame, 0);
    uintptr_t at = (uintptr_t)pcm;
    int mode = s->channels == 2 && s->options.ch_mode >= 0 ? assignments[s->options.ch_mode] : 0;
    uint64_t pcm_bytes, frame_bytes;
    bool ok;
    int ret;
    if (!owner || at < (uintptr_t)owner->data || at - (uintptr_t)owner->data > owner->size ||
        native_size > owner->size - (at - (uintptr_t)owner->data))
        return AVERROR_INVALIDDATA;

    if (HAVE_BIGENDIAN || bits == 24) {
        ViveFlacPcmMap *pack = bits == 24 ? (HAVE_BIGENDIAN ? vive_flac_pack24_be : vive_flac_pack24_le)
                              : bits == 16 ? vive_flac_pack16_be : vive_flac_pack32_be;
        uint64_t packed_bytes;
        av_fast_malloc(&s->md5_buffer, &s->md5_buffer_size, size);
        if (!s->md5_buffer)
            return AVERROR(ENOMEM);
        if (!pack(pcm, native_size, s->md5_buffer, size, 0, &packed_bytes) || packed_bytes != size)
            return AVERROR_EXTERNAL;
        pcm = s->md5_buffer;
    }
    ret = ff_get_encode_buffer(s->avctx, pkt, s->max_framesize, 0);
    if (ret < 0)
        return ret;
    if (mode)
        ok = vive_flac_encode_frame_mode(pcm, size, pkt->data, pkt->size, s->channels, s->samplerate,
                                         bits, frame->nb_samples, s->frame_count, mode, &pcm_bytes, &frame_bytes);
    else
        ok = vive_flac_encode_frame_bits(pcm, size, pkt->data, pkt->size, s->channels, s->samplerate,
                                         bits, frame->nb_samples, s->frame_count, &pcm_bytes, &frame_bytes);
    if (!ok)
        return AVERROR_INVALIDDATA;
    if (pcm_bytes != size || frame_bytes < FLAC_MIN_FRAME_SIZE || frame_bytes > (uint64_t)pkt->size)
        return AVERROR_EXTERNAL;
    return (int)frame_bytes;
}
#endif
