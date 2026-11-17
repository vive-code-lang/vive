/* FFmpeg's AVIO, AVStream, allocator and dictionary boundary.
 * SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_NISTSPHERE_ADAPTER_H
#define VIVE_NISTSPHERE_ADAPTER_H
#include "vive_nistsphere.h"

typedef struct {
    AVFormatContext *format;
    AVStream *stream;
} ViveNist;

static inline ViveNist *nist_job(uint64_t handle)
{
    return (ViveNist *)(uintptr_t)handle;
}

bool ff_vive_nist_stream(uint64_t h, uint64_t *status)
{
    ViveNist *job = nist_job(h);
    job->stream = avformat_new_stream(job->format, NULL);
    if (job->stream)
        job->stream->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    *status = job->stream ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_nist_read(uint64_t h, uint8_t *line, size_t capacity, uint64_t *length)
{
    *length = ff_get_line(nist_job(h)->format->pb, (char *)line, capacity);
    return true;
}

bool ff_vive_nist_eof(uint64_t h, uint64_t *done)
{
    *done = avio_feof(nist_job(h)->format->pb);
    return true;
}

bool ff_vive_nist_position(uint64_t h, uint64_t *at)
{
    *at = avio_tell(nist_job(h)->format->pb);
    return true;
}

bool ff_vive_nist_skip(uint64_t h, uint64_t count)
{
    avio_skip(nist_job(h)->format->pb, count);
    return true;
}

bool ff_vive_nist_field(uint64_t h, uint64_t field, uint64_t value)
{
    AVStream *st = nist_job(h)->stream;
    switch (field) {
    case 1: st->codecpar->ch_layout.nb_channels = value; break;
    case 2: st->codecpar->codec_id = AV_CODEC_ID_PCM_MULAW; break;
    case 4: st->duration = (int64_t)value; break;
    case 6: st->codecpar->sample_rate = (int32_t)value; break;
    case 7: st->codecpar->bits_per_coded_sample = (int32_t)value; break;
    }
    return true;
}

bool ff_vive_nist_metadata(uint64_t h, const uint8_t *line, size_t capacity, uint64_t key, uint64_t value)
{
    /* This demuxer treats metadata allocation as best effort. */
    av_dict_set(&nist_job(h)->format->metadata, (const char *)line + key, (const char *)line + value, AV_DICT_APPEND);
    return true;
}

bool ff_vive_nist_diagnose(uint64_t h, uint64_t kind, const uint8_t *bytes, size_t len, uint64_t at)
{
    AVFormatContext *s = nist_job(h)->format;
    const char *text = (const char *)bytes + at;
    if (kind == 0)
        av_log(s, AV_LOG_ERROR, "Failed to parse '%s' as metadata\n", text);
    else if (kind == 1)
        avpriv_request_sample(s, "sample byte format %s", text);
    else
        avpriv_request_sample(s, "coding %s", text);
    return true;
}

bool ff_vive_nist_configure(uint64_t h, uint64_t kind, uint64_t bits, uint64_t big, uint64_t align, uint64_t rate)
{
    AVStream *st = nist_job(h)->stream;
    st->codecpar->bits_per_coded_sample = bits;
    st->codecpar->block_align = align;
    switch (kind) {
    case 0: st->codecpar->codec_id = ff_get_pcm_codec_id(bits, 0, big, 0xffff); break;
    case 1: st->codecpar->codec_id = AV_CODEC_ID_PCM_ALAW; break;
    case 2: case 5: st->codecpar->codec_id = AV_CODEC_ID_PCM_MULAW; break;
    case 3: st->codecpar->codec_id = AV_CODEC_ID_SHORTEN; break;
    }
    avpriv_set_pts_info(st, 64, 1, (int32_t)rate);
    return true;
}

bool ff_vive_nist_marker(uint64_t h, uint64_t *status)
{
    AVCodecParameters *par = nist_job(h)->stream->codecpar;
    int rc = ff_alloc_extradata(par, 1);
    if (rc >= 0)
        par->extradata[0] = 1;
    *status = rc;
    return true;
}

static int ff_vive_nist_header(AVFormatContext *s)
{
    ViveNist job = { .format = s };
    uint8_t line[256], state[64], coding[32];
    uint64_t status;
    return vive_nist_header((uintptr_t)&job, line, sizeof(line), state, sizeof(state), coding, sizeof(coding),
                            AVERROR_INVALIDDATA, AVERROR_EOF, AVERROR_PATCHWELCOME, &status)
           ? (int)(int64_t)status : AVERROR_EXTERNAL;
}
#endif
