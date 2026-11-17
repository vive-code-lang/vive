/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MP4_PCM_ADAPTER_H
#define VIVE_MP4_PCM_ADAPTER_H
#include "libavutil/bswap.h"
#include "libavutil/intreadwrite.h"
#include "vive_mp4_pcm.h"

static inline int ff_vive_srat_read(AVFormatContext *fc, AVIOContext *pb, int64_t size, int isom)
{
    AVStream *st = fc->nb_streams ? fc->streams[fc->nb_streams-1] : NULL;
    int audio = st && st->codecpar->codec_type == AVMEDIA_TYPE_AUDIO;
    uint8_t body[8] = {0};
    uint64_t action, rate;

    /* Match avio_rb32 at physical EOF while staying within the declared box. */
    if (size >= (int64_t)sizeof(body) && audio && isom)
        avio_read(pb, body, sizeof(body));
    if (!vive_mp4_srat_read(body, sizeof(body), FFMAX(size, 0), !!st, audio, isom, &action, &rate))
        return AVERROR_INVALIDDATA;
    switch (action) {
    case 1: av_log(fc, AV_LOG_WARNING, "'srat' within non-audio sample entry, skip\n"); break;
    case 2: av_log(fc, AV_LOG_WARNING, "'srat' within non-isom, skip\n"); break;
    case 3: av_log(fc, AV_LOG_WARNING, "ignore invalid sample rate %d in 'srat'\n", (int32_t)rate); break;
    case 4:
        av_log(fc, AV_LOG_DEBUG, "overwrite sample rate from %d to %d by 'srat'\n",
               st->codecpar->sample_rate, (int)rate);
        st->codecpar->sample_rate = rate;
    }
    return 0;
}

static inline int ff_vive_pcmc_read(AVFormatContext *fc, AVIOContext *pb, int64_t size)
{
    AVStream *st = fc->nb_streams ? fc->streams[fc->nb_streams-1] : NULL;
    uint32_t tag = st ? ((MOVStreamContext *)st->priv_data)->format : 0;
    uint8_t body[6] = {0};
    size_t n = size >= (int64_t)sizeof(body) ? sizeof(body) : 0;
    uint64_t state, kind, bits;

    if (n)
        avio_read(pb, body, n);
    if (!vive_mp4_pcm_read(body, n, av_bswap32(tag), !!st, &state, &kind, &bits))
        return AVERROR_INVALIDDATA;
    switch (state) {
    case 0:
        st->codecpar->codec_id = ff_mov_get_lpcm_codec_id(bits, kind);
        st->codecpar->bits_per_coded_sample = bits;
        return 0;
    case 1: av_log(fc, AV_LOG_ERROR, "Empty pcmC box\n"); break;
    case 2: av_log(fc, AV_LOG_ERROR, "Unsupported 'pcmC' box with version %d, flags: %x", body[0], AV_RB24(body+1)); break;
    case 4: av_log(fc, AV_LOG_ERROR, "'pcmC' with invalid sample entry '%s'\n", av_fourcc2str(tag)); break;
    case 5: av_log(fc, AV_LOG_ERROR, "invalid pcm_sample_size %d for %s\n", (int)bits, av_fourcc2str(tag)); break;
    }
    return AVERROR_INVALIDDATA;
}

static inline int ff_vive_pcmc_write(AVIOContext *pb, const AVCodecParameters *par)
{
    static const uint32_t little[] = {
        AV_CODEC_ID_PCM_F32LE, AV_CODEC_ID_PCM_F64LE, AV_CODEC_ID_PCM_S16LE,
        AV_CODEC_ID_PCM_S24LE, AV_CODEC_ID_PCM_S32LE,
    };
    uint8_t atom[14];
    uint64_t used;
    if (!vive_mp4_pcm_write(atom, sizeof(atom), (const uint8_t *)little, sizeof(little),
                            par->codec_id, HAVE_BIGENDIAN, (uint32_t)par->bits_per_raw_sample,
                            av_get_exact_bits_per_sample(par->codec_id), &used))
        return AVERROR(EINVAL);
    avio_write(pb, atom, used);
    return used;
}

static inline int ff_vive_srat_write(AVIOContext *pb, const AVCodecParameters *par)
{
    uint8_t atom[16];
    uint64_t used;
    if (!vive_mp4_srat_write(atom, sizeof(atom), par->sample_rate, &used))
        return AVERROR(EINVAL);
    if (used)
        avio_write(pb, atom, used);
    return used;
}
#endif
