/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_QT_SOUND_READER_H
#define VIVE_QT_SOUND_READER_H
#include "vive_qt_sound.h"

bool ff_vive_qt_unrepresentable_rate(uint64_t wire, uint64_t *rate)
{
    *rate = (uint32_t)(int)av_int2double(wire);
    return true;
}

static inline int ff_vive_qt_sound_pcm(enum AVCodecID id)
{
    switch (id) {
    case AV_CODEC_ID_PCM_U8: case AV_CODEC_ID_PCM_S8:
    case AV_CODEC_ID_PCM_S16BE: case AV_CODEC_ID_PCM_S16LE:
    case AV_CODEC_ID_PCM_S24BE: case AV_CODEC_ID_PCM_S24LE:
    case AV_CODEC_ID_PCM_S32BE: case AV_CODEC_ID_PCM_S32LE:
    case AV_CODEC_ID_PCM_F32BE: case AV_CODEC_ID_PCM_F32LE:
    case AV_CODEC_ID_PCM_F64BE: case AV_CODEC_ID_PCM_F64LE:
    case AV_CODEC_ID_PCM_ALAW: case AV_CODEC_ID_PCM_MULAW:
        return 1;
    default:
        return 0;
    }
}

static inline int ff_vive_qt_sound_read(MOVContext *c, AVIOContext *pb, AVStream *st,
                                        MOVStreamContext *sc, const char *brands)
{
    uint8_t body[64] = {0};
    uint64_t length, vendor, cid, rate, channels, depth, flags, samples, bytes;
    for (unsigned i = 8; i < 28; i++)
        body[i] = avio_r8(pb);
    if (!vive_qt_sound_extent(body, 28, (const uint8_t *)brands, strlen(brands),
                              c->isom, sc->stsd_version, &length))
        return AVERROR_INVALIDDATA;
    for (unsigned i = 28; i < length; i++)
        body[i] = avio_r8(pb);
    if (!vive_qt_sound_read(body, length, length, &vendor, &cid, &rate, &channels,
                            &depth, &flags, &samples, &bytes))
        return AVERROR_INVALIDDATA;

    if (!c->isom)
        av_dict_set(&st->metadata, "vendor_id", av_fourcc2str(vendor), 0);
    st->codecpar->ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
    st->codecpar->ch_layout.nb_channels = channels;
    st->codecpar->sample_rate = rate;
    st->codecpar->bits_per_coded_sample = depth;
    sc->audio_cid = cid;
    if (length > 28) {
        sc->samples_per_frame = samples;
        sc->bytes_per_frame = bytes;
    }
    if (length == 64 && st->codecpar->codec_tag == MKTAG('l','p','c','m'))
        st->codecpar->codec_id = ff_mov_get_lpcm_codec_id(depth, flags);
    av_log(c->fc, AV_LOG_TRACE, "audio channels %d\n", AV_RB16(body + 16));
    av_log(c->fc, AV_LOG_TRACE, "version =%d, isom =%d\n", AV_RB16(body + 8), c->isom);
    return 0;
}
#endif
