/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct TheoraStream {
    AVFormatContext *format;
    AVStream *stream;
    struct ogg_stream *ogg;
} TheoraStream;

bool ff_vive_theora_allocate(uint64_t context, uint64_t *state)
{
    TheoraStream *job = (TheoraStream *)(uintptr_t)context;
    job->ogg->private = av_mallocz(sizeof(TheoraParams));
    *state = (uintptr_t)job->ogg->private;
    return true;
}

bool ff_vive_theora_comment(uint64_t context, const uint8_t *packet, size_t size)
{
    TheoraStream *job = (TheoraStream *)(uintptr_t)context;
    ff_vorbis_stream_comment(job->format, job->stream, packet, size);
    return true;
}

bool ff_vive_theora_warning(uint64_t context, uint64_t kind, uint64_t value)
{
    TheoraStream *job = (TheoraStream *)(uintptr_t)context;
    if (kind == 0)
        av_log(job->format, AV_LOG_ERROR, "Unknown header type %X\n", (unsigned)value);
    else if (kind == 1)
        av_log(job->format, AV_LOG_ERROR, "Too old or unsupported Theora (%x)\n", (unsigned)value);
    else
        av_log(job->format, AV_LOG_WARNING, "Invalid time base in theora stream, assuming 25 FPS\n");
    return true;
}

bool ff_vive_theora_version(uint64_t context, uint64_t version)
{
    TheoraParams *thp = ((TheoraStream *)(uintptr_t)context)->ogg->private;
    thp->version = version;
    return true;
}

bool ff_vive_theora_configure(uint64_t context, uint64_t width, uint64_t height, uint64_t rate,
                              uint64_t scale, uint64_t a, uint64_t b, uint64_t shift, uint64_t mask)
{
    TheoraStream *job = (TheoraStream *)(uintptr_t)context;
    AVStream *st = job->stream;
    TheoraParams *thp = job->ogg->private;
    st->codecpar->width = width;
    st->codecpar->height = height;
    avpriv_set_pts_info(st, 64, scale, rate);
    st->sample_aspect_ratio = (AVRational){ a, b };
    thp->gpshift = shift;
    thp->gpmask = mask;
    st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    st->codecpar->codec_id = AV_CODEC_ID_THEORA;
    ffstream(st)->need_parsing = AVSTREAM_PARSE_HEADERS;
    return true;
}

bool ff_vive_theora_resize(uint64_t context, uint64_t allocation, uint64_t *code)
{
    AVCodecParameters *par = ((TheoraStream *)(uintptr_t)context)->stream->codecpar;
    *code = av_reallocp(&par->extradata, allocation);
    return true;
}

bool ff_vive_theora_size(uint64_t context, uint64_t size)
{
    ((TheoraStream *)(uintptr_t)context)->stream->codecpar->extradata_size = size;
    return true;
}

bool ff_vive_theora_pad(uint64_t context, uint64_t at, uint64_t size)
{
    AVCodecParameters *par = ((TheoraStream *)(uintptr_t)context)->stream->codecpar;
    memset(par->extradata + at, 0, size);
    return true;
}

bool ff_vive_theora_append(uint64_t context, uint64_t old, uint64_t total, const uint8_t *data,
                           size_t size, uint64_t *written)
{
    AVCodecParameters *par = ((TheoraStream *)(uintptr_t)context)->stream->codecpar;
    return vive_ogg_theora_extra(par->extradata, total, old, data, size, written);
}

static int theora_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    TheoraStream job = { s, s->streams[idx], &ogg->streams[idx] };
    struct ogg_stream *os = job.ogg;
    TheoraParams *thp = os->private;
    size_t available = (size_t)(os->bufpos - os->pstart) + AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t status;
    return vive_ogg_theora_read((uintptr_t)&job, os->buf + os->pstart, available, os->psize,
                                !!thp, thp ? thp->version : 0, job.stream->codecpar->extradata_size,
                                AV_INPUT_BUFFER_PADDING_SIZE, AVERROR_INVALIDDATA, AVERROR(ENOSYS),
                                AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}

static uint64_t theora_gptopts(AVFormatContext *s, int idx, uint64_t gp, int64_t *dts)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    TheoraParams *thp = os->private;
    uint64_t pts, flags;
    if (!vive_ogg_theora_position(gp, !!thp, thp ? thp->gpshift : 0, thp ? thp->gpmask : 0,
                                  thp ? thp->version : 0, os->pflags, AV_PKT_FLAG_KEY, &pts, &flags))
        return AV_NOPTS_VALUE;
    os->pflags = flags;
    if (dts)
        *dts = pts;
    return pts;
}

static int theora_packet(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    TheoraParams *thp = os->private;
    AVStream *st = s->streams[idx];
    uint64_t pts, dts, start, length, flags, duration;
    if (!vive_ogg_theora_timing(os->segments + os->segp, os->nsegs - os->segp, os->lastpts,
                                os->lastdts, !!(os->flags & OGG_FLAG_EOS), os->psize, os->pduration,
                                os->granule, !!thp, thp ? thp->gpshift : 0, thp ? thp->gpmask : 0,
                                thp ? thp->version : 0, st->start_time, st->duration, os->pflags,
                                AV_PKT_FLAG_KEY, &pts, &dts, &start, &length, &flags, &duration))
        return AVERROR_INVALIDDATA;
    os->lastpts = pts;
    os->lastdts = dts;
    st->start_time = start;
    st->duration = length;
    os->pflags = flags;
    os->pduration = duration;
    return 0;
}
