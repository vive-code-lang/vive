/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct Vp8Mapping {
    AVFormatContext *format;
    AVStream *stream;
} Vp8Mapping;

bool ff_vive_ogg_vp8_identify(uint64_t context, uint64_t width, uint64_t height, uint64_t a,
                              uint64_t b, uint64_t rate, uint64_t scale)
{
    AVStream *st = ((Vp8Mapping *)(uintptr_t)context)->stream;
    st->codecpar->width = width;
    st->codecpar->height = height;
    st->sample_aspect_ratio = (AVRational){ a, b };
    avpriv_set_pts_info(st, 64, scale, rate);
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = AV_CODEC_ID_VP8;
    ffstream(st)->need_parsing = AVSTREAM_PARSE_HEADERS;
    return true;
}

bool ff_vive_ogg_vp8_comment(uint64_t context, const uint8_t *data, size_t size)
{
    Vp8Mapping *job = (Vp8Mapping *)(uintptr_t)context;
    ff_vorbis_stream_comment(job->format, job->stream, data, size);
    return true;
}

bool ff_vive_ogg_vp8_warning(uint64_t context, uint64_t kind, uint64_t major, uint64_t minor)
{
    AVFormatContext *s = ((Vp8Mapping *)(uintptr_t)context)->format;
    if (kind == 3)
        av_log(s, AV_LOG_ERROR, "Invalid OggVP8 header packet");
    else if (kind == 4)
        av_log(s, AV_LOG_WARNING, "Unknown OggVP8 version %d.%d\n", (int)major, (int)minor);
    else
        av_log(s, AV_LOG_ERROR, "Unknown VP8 header type 0x%02X\n", (int)major);
    return true;
}

static int vp8_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    Vp8Mapping job = { s, s->streams[idx] };
    uint64_t result;
    return vive_ogg_vp8_read((uintptr_t)&job, os->buf + os->pstart, os->psize, AVERROR_INVALIDDATA,
                             &result) ? (int)result : AVERROR_INVALIDDATA;
}

static uint64_t vp8_gptopts(AVFormatContext *s, int idx, uint64_t gp, int64_t *dts)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    uint64_t stamp, flags;
    if (!vive_ogg_vp8_position(gp, os->pflags, AV_PKT_FLAG_KEY, &stamp, &flags))
        return AV_NOPTS_VALUE;
    os->pflags = flags;
    if (dts)
        *dts = stamp;
    return stamp;
}

static int vp8_packet(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    AVStream *st = s->streams[idx];
    uint64_t pts, dts, start, length, flags, duration;
    size_t available = (size_t)(os->bufpos - os->pstart) + AV_INPUT_BUFFER_PADDING_SIZE;
    if (!vive_ogg_vp8_timing(os->buf + os->pstart, available, os->segments + os->segp,
                             os->nsegs - os->segp, os->psize, os->lastpts, os->lastdts,
                             !!(os->flags & OGG_FLAG_EOS), os->pduration, os->granule,
                             st->start_time, st->duration, os->pflags, AV_PKT_FLAG_KEY,
                             &pts, &dts, &start, &length, &flags, &duration))
        return AVERROR_INVALIDDATA;
    os->lastpts = pts;
    os->lastdts = dts;
    st->start_time = start;
    st->duration = length;
    os->pflags = flags;
    os->pduration = duration;
    return 0;
}
