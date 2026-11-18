/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct OggOpusStream {
    AVFormatContext *format;
    AVStream *stream;
    struct ogg_stream *ogg;
} OggOpusStream;

static OggOpusStream *opus_job(uint64_t raw)
{
    return (OggOpusStream *)(uintptr_t)raw;
}

bool ff_vive_ogg_opus_allocate(uint64_t raw, uint64_t *state)
{
    struct ogg_stream *os = opus_job(raw)->ogg;
    os->private = av_mallocz(sizeof(struct oggopus_private));
    *state = (uintptr_t)os->private;
    return true;
}

bool ff_vive_ogg_opus_classify(uint64_t raw)
{
    AVCodecParameters *par = opus_job(raw)->stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_id = AV_CODEC_ID_OPUS;
    return true;
}

bool ff_vive_ogg_opus_channels_warning(uint64_t raw)
{
    av_log(opus_job(raw)->format, AV_LOG_ERROR, "Channel change is not supported\n");
    return true;
}

bool ff_vive_ogg_opus_fields(uint64_t raw, uint64_t channels, uint64_t pre)
{
    OggOpusStream *job = opus_job(raw);
    struct oggopus_private *priv = job->ogg->private;
    job->stream->codecpar->ch_layout.nb_channels = channels;
    priv->pre_skip = pre;
    job->stream->codecpar->initial_padding = pre;
    job->ogg->start_trimming = pre;
    return true;
}

bool ff_vive_ogg_opus_extra(uint64_t raw, const uint8_t *packet, size_t size, uint64_t *code)
{
    AVCodecParameters *par = opus_job(raw)->stream->codecpar;
    int ret = ff_alloc_extradata(par, size);
    *code = ret;
    if (ret >= 0)
        memcpy(par->extradata, packet, size);
    return true;
}

bool ff_vive_ogg_opus_rate(uint64_t raw, uint64_t rate, uint64_t preroll)
{
    AVStream *st = opus_job(raw)->stream;
    st->codecpar->sample_rate = rate;
    st->codecpar->seek_preroll = preroll;
    avpriv_set_pts_info(st, 64, 1, rate);
    return true;
}

bool ff_vive_ogg_opus_need_comments(uint64_t raw, uint64_t count)
{
    struct oggopus_private *priv = opus_job(raw)->ogg->private;
    priv->need_comments = count;
    return true;
}

bool ff_vive_ogg_opus_comment(uint64_t raw, const uint8_t *packet, size_t size)
{
    OggOpusStream *job = opus_job(raw);
    ff_vorbis_stream_comment(job->format, job->stream, packet, size);
    return true;
}

bool ff_vive_ogg_opus_update(uint64_t raw, const uint8_t *packet, size_t size, uint64_t *code)
{
    OggOpusStream *job = opus_job(raw);
    *code = ff_vorbis_update_metadata(job->format, job->stream, packet, size);
    return true;
}

bool ff_vive_ogg_opus_granule_warning(uint64_t raw, uint64_t granule)
{
    av_log(opus_job(raw)->format, AV_LOG_ERROR, "Unsupported huge granule pos %"PRId64"\n", (int64_t)granule);
    return true;
}

bool ff_vive_ogg_opus_corrupt(uint64_t raw)
{
    opus_job(raw)->ogg->pflags |= AV_PKT_FLAG_CORRUPT;
    return true;
}

bool ff_vive_ogg_opus_start(uint64_t raw, uint64_t origin)
{
    opus_job(raw)->stream->start_time = origin;
    return true;
}

bool ff_vive_ogg_opus_timestamps(uint64_t raw, uint64_t stamp)
{
    struct ogg_stream *os = opus_job(raw)->ogg;
    os->lastpts = os->lastdts = stamp;
    return true;
}

bool ff_vive_ogg_opus_duration(uint64_t raw, uint64_t next, uint64_t duration)
{
    struct ogg_stream *os = opus_job(raw)->ogg;
    struct oggopus_private *priv = os->private;
    priv->cur_dts = next;
    os->pduration = duration;
    return true;
}

bool ff_vive_ogg_opus_trim(uint64_t raw, uint64_t trim, uint64_t visible)
{
    OggOpusStream *job = opus_job(raw);
    job->ogg->end_trimming = trim;
    av_log(job->format, AV_LOG_DEBUG, "Last packet was truncated to %d due to end trimming.\n", (int)visible);
    return true;
}

static int opus_header(AVFormatContext *avf, int idx)
{
    struct ogg *ogg = avf->priv_data;
    OggOpusStream job = { avf, avf->streams[idx], &ogg->streams[idx] };
    struct ogg_stream *os = job.ogg;
    struct oggopus_private *priv = os->private;
    uint64_t status;
    return vive_ogg_opus_read_header((uintptr_t)&job, os->buf + os->pstart, os->psize,
                                     !!(os->flags & OGG_FLAG_BOS), !!priv, priv ? priv->need_comments : 0,
                                     job.stream->codecpar->ch_layout.nb_channels, AVERROR_INVALIDDATA,
                                     AVERROR_PATCHWELCOME, AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}

static int opus_packet(AVFormatContext *avf, int idx)
{
    struct ogg *ogg = avf->priv_data;
    OggOpusStream job = { avf, avf->streams[idx], &ogg->streams[idx] };
    struct ogg_stream *os = job.ogg;
    struct oggopus_private *priv = os->private;
    uint64_t status;
    return vive_ogg_opus_read_packet((uintptr_t)&job, os->buf + os->pstart, os->bufpos - os->pstart,
                                     os->psize, os->segments + os->segp, os->nsegs - os->segp,
                                     os->granule, os->lastpts, !!(os->flags & OGG_FLAG_EOS), priv->cur_dts,
                                     priv->pre_skip, job.stream->start_time, job.stream->codecpar->ch_layout.nb_channels,
                                     AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, AVERROR_BUG,
                                     &status) ? (int)status : AVERROR_BUG;
}
