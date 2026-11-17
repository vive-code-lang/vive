/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int vp8_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    AVStream *st = s->streams[idx];
    const uint8_t *p = os->buf + os->pstart;
    uint64_t action, w, h, a, b, rate, scale;

    if (!vive_ogg_vp8_header(p, os->psize, &action, &w, &h, &a, &b, &rate, &scale))
        return AVERROR_INVALIDDATA;
    if (action == 0)
        return 0;
    if (action == 1) {
        st->codecpar->width = w;
        st->codecpar->height = h;
        st->sample_aspect_ratio = (AVRational){ a, b };
        avpriv_set_pts_info(st, 64, scale, rate);
        st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
        st->codecpar->codec_id = AV_CODEC_ID_VP8;
        ffstream(st)->need_parsing = AVSTREAM_PARSE_HEADERS;
    } else if (action == 2) {
        ff_vorbis_stream_comment(s, st, p + 7, os->psize - 7);
    } else {
        if (action == 3)
            av_log(s, AV_LOG_ERROR, "Invalid OggVP8 header packet");
        if (action == 4)
            av_log(s, AV_LOG_WARNING, "Unknown OggVP8 version %d.%d\n", p[6], p[7]);
        if (action == 6)
            av_log(s, AV_LOG_ERROR, "Unknown VP8 header type 0x%02X\n", p[5]);
        return AVERROR_INVALIDDATA;
    }
    return 1;
}

static uint64_t vp8_gptopts(AVFormatContext *s, int idx, uint64_t granule, int64_t *dts)
{
    struct ogg *ogg = s->priv_data;
    uint64_t stamp, key;
    if (!vive_ogg_vp8_granule(granule, &stamp, &key))
        return AV_NOPTS_VALUE;
    if (key)
        ogg->streams[idx].pflags |= AV_PKT_FLAG_KEY;
    if (dts)
        *dts = (int64_t)stamp;
    return stamp;
}

static int vp8_packet(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    const uint8_t *p = os->buf + os->pstart;
    size_t available = (size_t)(os->bufpos - os->pstart) + AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t active, visible, duration;
    if (!vive_ogg_vp8_packet(p, available, os->psize, os->lastpts, !!(os->flags & OGG_FLAG_EOS),
                             os->pduration, &active, &visible, &duration))
        return AVERROR_INVALIDDATA;
    if (active) {
        AVStream *st = s->streams[idx];
        uint64_t stamp, key, start, length;
        if (!vive_ogg_vp8_anchor(p, available, os->segments + os->segp, os->nsegs - os->segp,
                                 os->psize, visible, os->granule, st->start_time, st->duration,
                                 &stamp, &key, &start, &length))
            return AVERROR_INVALIDDATA;
        os->lastpts = os->lastdts = (int64_t)stamp;
        st->start_time = (int64_t)start;
        st->duration = (int64_t)length;
        if (key)
            os->pflags |= AV_PKT_FLAG_KEY;
    }
    os->pduration = duration;
    return 0;
}
