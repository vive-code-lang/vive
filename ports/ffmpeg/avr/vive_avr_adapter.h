/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_avr.h"

typedef struct {
    AVFormatContext *format;
    AVStream *stream;
} ViveAVR;

static inline ViveAVR *avr_job(uint64_t h)
{
    return (ViveAVR *)(uintptr_t)h;
}

bool ff_vive_avr_stream(uint64_t h, uint64_t *status)
{
    ViveAVR *job = avr_job(h);
    job->stream = avformat_new_stream(job->format, NULL);
    if (job->stream)
        job->stream->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    *status = job->stream ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_avr_skip(uint64_t h, uint64_t bytes)
{
    avio_skip(avr_job(h)->format->pb, bytes);
    return true;
}

bool ff_vive_avr_get(uint64_t h, uint64_t bytes, uint64_t *value)
{
    AVIOContext *pb = avr_job(h)->format->pb;
    *value = bytes == 2 ? avio_rb16(pb) : avio_rb24(pb);
    return true;
}

bool ff_vive_avr_request(uint64_t h, uint64_t kind, uint64_t first, uint64_t second)
{
    AVFormatContext *s = avr_job(h)->format;
    if (kind == 0)
        avpriv_request_sample(s, "chan %d", (int)first);
    else
        avpriv_request_sample(s, "Bps %d and sign %d", (int)first, (int)second);
    return true;
}

bool ff_vive_avr_field(uint64_t h, uint64_t field, uint64_t value)
{
    AVCodecParameters *par = avr_job(h)->stream->codecpar;
    if (field == 0)
        par->ch_layout.nb_channels = value;
    else if (field == 1)
        par->bits_per_coded_sample = value;
    else
        par->sample_rate = value;
    return true;
}

bool ff_vive_avr_codec(uint64_t h, uint64_t bits, uint64_t signs, uint64_t *supported)
{
    AVCodecParameters *par = avr_job(h)->stream->codecpar;
    par->codec_id = ff_get_pcm_codec_id(bits, 0, 1, signs);
    *supported = par->codec_id != AV_CODEC_ID_NONE;
    return true;
}

bool ff_vive_avr_finish(uint64_t h, uint64_t rate, uint64_t align)
{
    AVStream *st = avr_job(h)->stream;
    st->codecpar->block_align = align;
    avpriv_set_pts_info(st, 64, 1, rate);
    return true;
}

static int ff_vive_avr_header(AVFormatContext *s)
{
    ViveAVR job = { .format = s };
    uint64_t status;
    return vive_avr_header((uintptr_t)&job, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &status)
           ? (int)(int64_t)status : AVERROR_EXTERNAL;
}
