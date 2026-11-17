/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_w64_mux.h"

typedef struct {
    AVFormatContext *format;
    AVIOContext *pb;
    WAVMuxContext *wav;
} ViveW64Output;

bool ff_vive_w64_prefix(uint64_t context)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    uint8_t buffer[40];
    if (!vive_w64_mux_prefix(ff_w64_guid_riff, sizeof(ff_w64_guid_riff),
                             ff_w64_guid_wave, sizeof(ff_w64_guid_wave), buffer, sizeof(buffer)))
        return false;
    avio_write(out->pb, buffer, 16);
    avio_wl64(out->pb, AV_RL64(buffer + 16));
    avio_write(out->pb, buffer + 24, 16);
    return true;
}

bool ff_vive_w64_begin(uint64_t context, uint64_t kind, uint64_t *start)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    const uint8_t *id = kind == 3 ? ff_w64_guid_fmt : kind == 4 ? ff_w64_guid_fact : ff_w64_guid_data;
    uint8_t buffer[24];
    *start = avio_tell(out->pb);
    if (!vive_w64_mux_marker(id, 16, buffer, sizeof(buffer)))
        return false;
    avio_write(out->pb, buffer, 16);
    avio_wl64(out->pb, AV_RL64(buffer + 16));
    return true;
}

bool ff_vive_w64_descriptor(uint64_t context, uint64_t *status)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    int ret = ff_put_wav_header(out->format, out->pb, out->format->streams[0]->codecpar, 0);
    if (ret < 0)
        av_log(out->format, AV_LOG_ERROR, "Codec %s not supported\n",
               avcodec_get_name(out->format->streams[0]->codecpar->codec_id));
    *status = (uint32_t)ret;
    return true;
}

bool ff_vive_w64_tell(uint64_t context, uint64_t *position)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    *position = avio_tell(out->pb);
    return true;
}

bool ff_vive_w64_pad(uint64_t context, uint64_t count)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    ffio_fill(out->pb, 0, count);
    return true;
}

bool ff_vive_w64_output_seek(uint64_t context, uint64_t target)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    avio_seek(out->pb, target, SEEK_SET);
    return true;
}

bool ff_vive_w64_put64(uint64_t context, uint64_t value)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    avio_wl64(out->pb, value);
    return true;
}

bool ff_vive_w64_remember(uint64_t context, uint64_t kind, uint64_t start)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    WAVMuxContext *wav = out->wav;
    if (kind == 4) wav->fact_pos = start;
    else wav->data = start;
    return true;
}

bool ff_vive_w64_codec_tag(uint64_t context, uint64_t *tag)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    *tag = out->format->streams[0]->codecpar->codec_tag;
    return true;
}

bool ff_vive_w64_fact_seekable(uint64_t context, uint64_t *seekable)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    *seekable = out->format->pb->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}

bool ff_vive_w64_sample_state(uint64_t context, uint64_t *fact, uint64_t *minimum,
                              uint64_t *maximum, uint64_t *last, uint64_t *rate,
                              uint64_t *num, uint64_t *den)
{
    ViveW64Output *out = (ViveW64Output *)(uintptr_t)context;
    AVStream *st = out->format->streams[0];
    *fact = out->wav->fact_pos;
    *minimum = out->wav->minpts;
    *maximum = out->wav->maxpts;
    *last = out->wav->last_duration;
    *rate = st->codecpar->sample_rate;
    *num = st->time_base.num;
    *den = st->time_base.den;
    return true;
}

bool ff_vive_w64_packet_bytes(uint64_t io, const uint8_t *data, size_t length)
{
    avio_write((AVIOContext *)(uintptr_t)io, data, length);
    return true;
}

bool ff_vive_w64_packet_clock(uint64_t job, uint64_t *low, uint64_t *high, uint64_t *last)
{
    const WAVMuxContext *w = ((AVFormatContext *)(uintptr_t)job)->priv_data;
    *low = w->minpts; *high = w->maxpts; *last = w->last_duration;
    return true;
}

bool ff_vive_w64_packet_publish(uint64_t job, uint64_t low, uint64_t high, uint64_t last)
{
    WAVMuxContext *w = ((AVFormatContext *)(uintptr_t)job)->priv_data;
    w->minpts = (int64_t)low;
    w->maxpts = (int64_t)high;
    w->last_duration = (int64_t)last;
    return true;
}

bool ff_vive_w64_packet_no_pts(uint64_t job)
{
    av_log((AVFormatContext *)(uintptr_t)job, AV_LOG_ERROR, "wav_write_packet: NOPTS\n");
    return true;
}

static int ff_vive_w64_write_packet(AVFormatContext *s, AVPacket *p)
{
    return vive_w64_packet((uintptr_t)s, (uintptr_t)s->pb, p->data, p->size, p->pts, p->duration)
           ? 0 : AVERROR_EXTERNAL;
}
