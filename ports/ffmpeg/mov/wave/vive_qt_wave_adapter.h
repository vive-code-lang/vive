/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_QT_WAVE_ADAPTER_H
#define VIVE_QT_WAVE_ADAPTER_H
#include "vive_qt_wave.h"

/* The FFmpeg codec enum is a property of the compiled host. */
static const uint32_t ff_vive_pcm_pairs[][2] = {
    { AV_CODEC_ID_PCM_S16BE, AV_CODEC_ID_PCM_S16LE },
    { AV_CODEC_ID_PCM_S24BE, AV_CODEC_ID_PCM_S24LE },
    { AV_CODEC_ID_PCM_S32BE, AV_CODEC_ID_PCM_S32LE },
    { AV_CODEC_ID_PCM_F32BE, AV_CODEC_ID_PCM_F32LE },
    { AV_CODEC_ID_PCM_F64BE, AV_CODEC_ID_PCM_F64LE },
};

static inline int ff_vive_qt_wave_route(AVFormatContext *fc, int64_t size)
{
    uint64_t action;
    enum AVCodecID id = fc->nb_streams ? fc->streams[fc->nb_streams-1]->codecpar->codec_id : AV_CODEC_ID_NONE;
    if (!vive_qt_wave_read((const uint8_t *)ff_vive_pcm_pairs, sizeof(ff_vive_pcm_pairs), id,
                           HAVE_BIGENDIAN, size, !!fc->nb_streams, &action))
        return AVERROR_INVALIDDATA;
    return action;
}

static inline int ff_vive_qt_enda_read(AVFormatContext *fc, AVIOContext *pb)
{
    AVStream *st = fc->nb_streams ? fc->streams[fc->nb_streams-1] : NULL;
    uint8_t body[2];
    uint64_t value, target;
    AV_WB16(body, avio_rb16(pb));
    if (!vive_qt_enda_read(body, sizeof(body), (const uint8_t *)ff_vive_pcm_pairs, sizeof(ff_vive_pcm_pairs),
                           st ? st->codecpar->codec_id : AV_CODEC_ID_NONE, HAVE_BIGENDIAN, &value, &target))
        return AVERROR_INVALIDDATA;
    av_log(fc, AV_LOG_TRACE, "enda %d\n", (int)value);
    if (st)
        st->codecpar->codec_id = target;
    return 0;
}

static inline int ff_vive_qt_pcm_wave_write(AVIOContext *pb, const AVCodecParameters *par, uint32_t tag)
{
    uint8_t wave[38];
    uint64_t used;
    if (!vive_qt_wave_write(wave, sizeof(wave), (const uint8_t *)ff_vive_pcm_pairs, sizeof(ff_vive_pcm_pairs),
                            par->codec_id, HAVE_BIGENDIAN, tag, &used))
        return AVERROR(EINVAL);
    if (used)
        avio_write(pb, wave, used);
    return used;
}
#endif
