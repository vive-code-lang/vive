/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_wav_input.h"

bool ff_vive_wav_default_size(uint64_t parameters, uint64_t *size)
{
    *size = (uint32_t)ff_pcm_default_packet_size((AVCodecParameters *)(uintptr_t)parameters);
    return true;
}

typedef struct WavProbeContext {
    AVFormatContext *format;
    WAVDemuxContext *wav;
} WavProbeContext;

bool ff_vive_wav_seekback(uint64_t context, uint64_t size, uint64_t *status)
{
    *status = (uint32_t)ffio_ensure_seekback(((WavProbeContext *)(uintptr_t)context)->format->pb, size);
    return true;
}

bool ff_vive_wav_probe_alloc(uint64_t context, uint64_t size, uint64_t padding, uint64_t *buffer, uint64_t *saved)
{
    uint8_t *p = av_malloc(size + padding);
    *buffer = (uintptr_t)p;
    *saved = p ? avio_tell(((WavProbeContext *)(uintptr_t)context)->format->pb) : 0;
    return true;
}

bool ff_vive_wav_probe_read(uint64_t context, uint64_t buffer, uint64_t size, uint64_t *status)
{
    *status = (uint32_t)avio_read(((WavProbeContext *)(uintptr_t)context)->format->pb, (uint8_t *)(uintptr_t)buffer, size);
    return true;
}

bool ff_vive_wav_probe_codec(uint64_t buffer, uint64_t size, uint64_t *status, uint64_t *codec)
{
    enum AVCodecID id = AV_CODEC_ID_NONE;
#if CONFIG_SPDIF_DEMUXER
    *status = (uint32_t)ff_spdif_probe((const uint8_t *)(uintptr_t)buffer, size, &id);
#else
    *status = 0;
#endif
    *codec = id;
    return true;
}

bool ff_vive_wav_probe_publish(uint64_t context, uint64_t codec)
{
    WavProbeContext *p = (void *)(uintptr_t)context;
    p->format->streams[0]->codecpar->codec_id = codec;
    p->wav->spdif = 1;
    return true;
}

bool ff_vive_wav_probe_restore(uint64_t context, uint64_t saved, uint64_t buffer)
{
    avio_seek(((WavProbeContext *)(uintptr_t)context)->format->pb, (int64_t)saved, SEEK_SET);
    av_free((void *)(uintptr_t)buffer);
    return true;
}

