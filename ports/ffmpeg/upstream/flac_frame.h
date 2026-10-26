/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_FLAC_FRAME_H
#define VIVE_FFMPEG_FLAC_FRAME_H

#include "flac_vive.h"
#include "libavutil/intreadwrite.h"

/* Only real STREAMINFO with an ordered legal block range can select Vive.
   FFmpeg also synthesizes 65535 when decoding headerless native frames. */
static int vive_flac_bound(const uint8_t *info)
{
    int min = AV_RB16(info), max = AV_RB16(info + 2);
    return min >= FLAC_MIN_BLOCKSIZE && min <= max ? max : 0;
}

static int vive_flac_decode(FLACContext *s, AVFrame *frame, const AVPacket *packet)
{
    int channels = s->stream_info.channels;
    enum AVSampleFormat fmt = s->avctx->sample_fmt;
    int planar = av_sample_fmt_is_planar(fmt);
    int width = s->stream_info.bps <= 16 ? 2 : 4;
    int output_width = av_get_bytes_per_sample(fmt);
    int direct = !HAVE_BIGENDIAN && width == output_width && (!planar || channels == 1);
    size_t expected = (size_t)s->blocksize * channels * width;
    uint64_t pcm_bytes, consumed_bytes;
    uint8_t *packed;
    int ret;

    frame->nb_samples = s->blocksize;
    ret = ff_thread_get_buffer(s->avctx, frame, 0);
    if (ret < 0)
        return ret;

    /* The existing decode scratch holds maxBlock S32 samples per channel. */
    packed = direct ? frame->extended_data[0] : s->decoded_buffer;
    if (!vive_flac_frame(packet->data, packet->size, packed, expected, channels,
                         s->stream_info.samplerate, s->stream_info.bps, s->vive_max_block,
                         &pcm_bytes, &consumed_bytes))
        return AVERROR_INVALIDDATA;
    if (pcm_bytes != expected || !consumed_bytes || consumed_bytes > (uint64_t)packet->size)
        return AVERROR_EXTERNAL;

    if (!direct) {
        for (int ch = 0; ch < channels; ++ch) {
            uint8_t *plane = frame->extended_data[planar ? ch : 0];
            for (int i = 0; i < s->blocksize; ++i) {
                size_t index = (size_t)i * channels + ch;
                size_t dst = planar ? (size_t)i : index;
                if (width == 4)
                    AV_WN32(plane + 4 * dst, AV_RL32(packed + 4 * index));
                else if (output_width == 4)
                    AV_WN32(plane + 4 * dst, (uint32_t)AV_RL16(packed + 2 * index) << 16);
                else
                    AV_WN16(plane + 2 * dst, AV_RL16(packed + 2 * index));
            }
        }
    }
    return (int)consumed_bytes;
}

#endif
