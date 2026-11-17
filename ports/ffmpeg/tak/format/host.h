/* Raw TAK AVIO, AVStream and allocation operations. SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tak_format_exports.h"

typedef struct {
    AVFormatContext *format;
    AVStream *stream;
    AVPacket *packet;
    uint8_t *buffer;
    TAKStreamInfo info;
} ViveTAKFormat;

static inline ViveTAKFormat *tak_job(uint64_t handle)
{
    return (ViveTAKFormat *)(uintptr_t)handle;
}

bool ff_vive_takfmt_open(uint64_t h, uint64_t *status)
{
    ViveTAKFormat *job = tak_job(h);
    job->stream = avformat_new_stream(job->format, NULL);
    if (job->stream) {
        job->stream->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
        job->stream->codecpar->codec_id = AV_CODEC_ID_TAK;
        ffstream(job->stream)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    }
    *status = job->stream ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_takfmt_scalar(uint64_t h, uint64_t width, uint64_t big, uint64_t *value)
{
    AVIOContext *pb = tak_job(h)->format->pb;
    if (width == 1)
        *value = avio_r8(pb);
    else if (width == 4)
        *value = avio_rl32(pb);
    else
        *value = big ? avio_rb24(pb) : avio_rl24(pb);
    return true;
}

bool ff_vive_takfmt_eof(uint64_t h, uint64_t *done)
{
    *done = avio_feof(tak_job(h)->format->pb);
    return true;
}

bool ff_vive_takfmt_seekable(uint64_t h, uint64_t *yes)
{
    *yes = tak_job(h)->format->pb->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}

bool ff_vive_takfmt_tell(uint64_t h, uint64_t *position)
{
    *position = avio_tell(tak_job(h)->format->pb);
    return true;
}

bool ff_vive_takfmt_seek(uint64_t h, uint64_t at, uint64_t absolute, uint64_t *position)
{
    *position = avio_seek(tak_job(h)->format->pb, (int64_t)at, absolute ? SEEK_SET : SEEK_CUR);
    return true;
}

bool ff_vive_takfmt_bounds(uint64_t h, uint64_t *bounded, uint64_t *limit)
{
    TAKDemuxContext *tc = tak_job(h)->format->priv_data;
    *bounded = tc->mlast_frame;
    *limit = tc->data_end;
    return true;
}

bool ff_vive_takfmt_set_bounds(uint64_t h, uint64_t bounded, uint64_t limit)
{
    TAKDemuxContext *tc = tak_job(h)->format->priv_data;
    tc->mlast_frame = bounded;
    tc->data_end = (int64_t)limit;
    return true;
}

bool ff_vive_takfmt_has_info(uint64_t h, uint64_t *present)
{
    *present = tak_job(h)->stream->codecpar->extradata != NULL;
    return true;
}

bool ff_vive_takfmt_alloc(uint64_t h, uint64_t count, uint64_t *status)
{
    ViveTAKFormat *job = tak_job(h);
    job->buffer = av_malloc(count + AV_INPUT_BUFFER_PADDING_SIZE);
    if (job->buffer)
        memset(job->buffer + count, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    *status = job->buffer ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_takfmt_release(uint64_t h)
{
    av_freep(&tak_job(h)->buffer);
    return true;
}

static unsigned long tak_format_avcrc(unsigned long state, const uint8_t *bytes, unsigned size)
{
    return av_crc(av_crc_get_table(AV_CRC_24_IEEE), state, bytes, size);
}

bool ff_vive_takfmt_crc_start(uint64_t h, uint64_t seed)
{
    ffio_init_checksum(tak_job(h)->format->pb, tak_format_avcrc, seed);
    return true;
}

bool ff_vive_takfmt_crc_value(uint64_t h, uint64_t *value)
{
    *value = ffio_get_checksum(tak_job(h)->format->pb);
    return true;
}

bool ff_vive_takfmt_crc_error(uint64_t h, uint64_t kind)
{
    AVFormatContext *s = tak_job(h)->format;
    if (kind == TAK_METADATA_MD5)
        av_log(s, AV_LOG_ERROR, "MD5 metadata block CRC error.\n");
    else
        av_log(s, AV_LOG_ERROR, "%d metadata block CRC error.\n", (int)kind);
    return true;
}

bool ff_vive_takfmt_read(uint64_t h, uint64_t count, uint64_t *status)
{
    ViveTAKFormat *job = tak_job(h);
    *status = ffio_read_size(job->format->pb, job->buffer, count);
    return true;
}

bool ff_vive_takfmt_read_md5(uint64_t h, uint8_t *dst, size_t count, uint64_t *status)
{
    *status = ffio_read_size(tak_job(h)->format->pb, dst, count);
    return true;
}

bool ff_vive_takfmt_streaminfo(uint64_t h, uint64_t count, uint64_t *samples, uint64_t *mask,
                               uint64_t *channels, uint64_t *status)
{
    ViveTAKFormat *job = tak_job(h);
    int ret = avpriv_tak_parse_streaminfo(&job->info, job->buffer, count);
    *status = ret;
    *samples = job->info.samples;
    *mask = job->info.ch_layout;
    *channels = job->info.channels;
    return true;
}

bool ff_vive_takfmt_duration(uint64_t h, uint64_t samples)
{
    tak_job(h)->stream->duration = samples;
    return true;
}

bool ff_vive_takfmt_mask(uint64_t h, uint64_t mask)
{
    av_channel_layout_from_mask(&tak_job(h)->stream->codecpar->ch_layout, mask);
    return true;
}

bool ff_vive_takfmt_channels(uint64_t h, uint64_t count)
{
    AVChannelLayout *layout = &tak_job(h)->stream->codecpar->ch_layout;
    av_channel_layout_uninit(layout);
    layout->order = AV_CHANNEL_ORDER_UNSPEC;
    layout->nb_channels = count;
    return true;
}

bool ff_vive_takfmt_attach(uint64_t h, uint64_t count)
{
    ViveTAKFormat *job = tak_job(h);
    AVStream *st = job->stream;
    AVCodecParameters *par = st->codecpar;
    par->bits_per_coded_sample = job->info.bps;
    par->sample_rate = job->info.sample_rate;
    st->start_time = 0;
    avpriv_set_pts_info(st, 64, 1, par->sample_rate);
    par->extradata = job->buffer;
    par->extradata_size = count;
    job->buffer = NULL;
    return true;
}

bool ff_vive_takfmt_prefix(uint64_t h, uint64_t *value)
{
    *value = AV_RL64(tak_job(h)->buffer);
    return true;
}

bool ff_vive_takfmt_version(uint64_t h, uint64_t version)
{
    av_log(tak_job(h)->format, AV_LOG_VERBOSE, "encoder version: %0X\n", (unsigned)version);
    return true;
}

bool ff_vive_takfmt_md5(uint64_t h, const uint8_t *digest, size_t size)
{
    char hex[33];
    ff_data_to_hex(hex, digest, size, 1);
    av_log(tak_job(h)->format, AV_LOG_VERBOSE, "MD5=%s\n", hex);
    return true;
}

bool ff_vive_takfmt_ape(uint64_t h)
{
    ff_ape_parse_tag(tak_job(h)->format);
    return true;
}

bool ff_vive_takfmt_partial(uint64_t h, uint64_t *status)
{
    ViveTAKFormat *job = tak_job(h);
    *status = ff_raw_read_partial_packet(job->format, job->packet);
    return true;
}

bool ff_vive_takfmt_packet(uint64_t h, uint64_t count, uint64_t *status)
{
    ViveTAKFormat *job = tak_job(h);
    *status = av_get_packet(job->format->pb, job->packet, count);
    return true;
}

bool ff_vive_takfmt_packet_stream(uint64_t h, uint64_t index)
{
    tak_job(h)->packet->stream_index = index;
    return true;
}

static int tak_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_tak_format_probe(p->buf, p->buf_size, AVPROBE_SCORE_EXTENSION, &score) ? (int)score : 0;
}

static int tak_read_header(AVFormatContext *s)
{
    ViveTAKFormat job = { .format = s };
    uint8_t md5[16];
    uint64_t status;
    return vive_tak_format_header((uintptr_t)&job, md5, sizeof(md5), s->error_recognition & AV_EF_EXPLODE,
                                  AVERROR_INVALIDDATA, AVERROR_EOF, AVERROR_EXTERNAL, &status)
           ? (int)(int64_t)status : AVERROR_EXTERNAL;
}

static int raw_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    ViveTAKFormat job = { .format = s, .packet = pkt };
    uint64_t status;
    return vive_tak_format_packet((uintptr_t)&job, AVERROR_EOF, &status) ? (int)(int64_t)status : AVERROR_EXTERNAL;
}
