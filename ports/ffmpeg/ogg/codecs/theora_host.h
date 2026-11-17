/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int theora_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    AVStream *st = s->streams[idx];
    AVCodecParameters *par = st->codecpar;
    TheoraParams *thp = os->private;
    const uint8_t *data = os->buf + os->pstart;
    size_t available = (size_t)(os->bufpos - os->pstart) + AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t action, comment_at, total, written;
    int ret;

    if (!vive_ogg_theora_header(data, available, os->psize, thp ? thp->version : 0, &action, &comment_at))
        return AVERROR_INVALIDDATA;
    if (!action)
        return 0;
    if (!thp) {
        thp = av_mallocz(sizeof(*thp));
        if (!thp)
            return AVERROR(ENOMEM);
        os->private = thp;
    }
    if (comment_at)
        ff_vorbis_stream_comment(s, st, data + comment_at, os->psize - comment_at);
    if (action == 4) {
        av_log(s, AV_LOG_ERROR, "Unknown header type %X\n", data[0]);
        return AVERROR_INVALIDDATA;
    }
    if (action == 3)
        return AVERROR_INVALIDDATA;
    if (action == 1) {
        uint64_t status, version, width, height, rate, scale, sar_num, sar_den, shift, mask;
        if (!vive_ogg_theora_ident(data, available, os->psize, &status, &version, &width, &height,
                                   &rate, &scale, &sar_num, &sar_den, &shift, &mask))
            return AVERROR_INVALIDDATA;
        thp->version = version;
        if (status == 1) {
            av_log(s, AV_LOG_ERROR, "Too old or unsupported Theora (%x)\n", thp->version);
            return AVERROR(ENOSYS);
        }
        if (status == 2)
            av_log(s, AV_LOG_WARNING, "Invalid time base in theora stream, assuming 25 FPS\n");
        par->width = width;
        par->height = height;
        avpriv_set_pts_info(st, 64, scale, rate);
        st->sample_aspect_ratio = (AVRational){ sar_num, sar_den };
        thp->gpshift = shift;
        thp->gpmask = mask;
        par->codec_type = AVMEDIA_TYPE_VIDEO;
        par->codec_id = AV_CODEC_ID_THEORA;
        ffstream(st)->need_parsing = AVSTREAM_PARSE_HEADERS;
    }
    if (!vive_ogg_theora_extra_size(par->extradata_size, os->psize, &total))
        return AVERROR_INVALIDDATA;
    ret = av_reallocp(&par->extradata, total + AV_INPUT_BUFFER_PADDING_SIZE);
    if (ret < 0) {
        par->extradata_size = 0;
        return ret;
    }
    memset(par->extradata + total, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    if (!vive_ogg_theora_extra(par->extradata, total, par->extradata_size, data, os->psize, &written))
        return AVERROR_INVALIDDATA;
    par->extradata_size = written;
    return 1;
}

static uint64_t theora_gptopts(AVFormatContext *s, int idx, uint64_t gp, int64_t *dts)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    TheoraParams *thp = os->private;
    uint64_t stamp, key;
    if (!thp || !vive_ogg_theora_granule(gp, thp->gpshift, thp->gpmask, thp->version, &stamp, &key))
        return AV_NOPTS_VALUE;
    if (key)
        os->pflags |= AV_PKT_FLAG_KEY;
    if (dts)
        *dts = (int64_t)stamp;
    return stamp;
}

static int theora_packet(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    uint64_t active, duration;
    if (!vive_ogg_theora_packet(os->lastpts, !!(os->flags & OGG_FLAG_EOS), os->psize,
                                os->pduration, &active, &duration))
        return AVERROR_INVALIDDATA;
    if (active) {
        AVStream *st = s->streams[idx];
        TheoraParams *thp = os->private;
        uint64_t stamp, key, start, length;
        if (!vive_ogg_theora_anchor(os->segments + os->segp, os->nsegs - os->segp, os->granule,
                                    !!thp, thp ? thp->gpshift : 0, thp ? thp->gpmask : 0,
                                    thp ? thp->version : 0, st->start_time, st->duration,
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
