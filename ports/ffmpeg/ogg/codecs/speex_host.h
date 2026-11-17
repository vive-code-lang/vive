/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SpeexStream {
    AVFormatContext *format;
    AVStream *stream;
    struct ogg_stream *ogg;
} SpeexStream;

bool ff_vive_ogg_spx_allocate(uint64_t context, uint64_t *address)
{
    SpeexStream *job = (SpeexStream *)(uintptr_t)context;
    job->ogg->private = av_mallocz(sizeof(struct speex_params));
    *address = (uintptr_t)job->ogg->private;
    return true;
}

bool ff_vive_ogg_spx_classify(uint64_t context)
{
    AVCodecParameters *par = ((SpeexStream *)(uintptr_t)context)->stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_id = AV_CODEC_ID_SPEEX;
    return true;
}

bool ff_vive_ogg_spx_rate(uint64_t context, uint64_t rate)
{
    ((SpeexStream *)(uintptr_t)context)->stream->codecpar->sample_rate = rate;
    return true;
}

bool ff_vive_ogg_spx_layout(uint64_t context, uint64_t channels)
{
    av_channel_layout_default(&((SpeexStream *)(uintptr_t)context)->stream->codecpar->ch_layout, channels);
    return true;
}

bool ff_vive_ogg_spx_size(uint64_t context, uint64_t size)
{
    struct speex_params *spx = ((SpeexStream *)(uintptr_t)context)->ogg->private;
    spx->packet_size = size;
    return true;
}

bool ff_vive_ogg_spx_extra(uint64_t context, const uint8_t *data, size_t size, uint64_t *status)
{
    AVCodecParameters *par = ((SpeexStream *)(uintptr_t)context)->stream->codecpar;
    int ret = ff_alloc_extradata(par, size);
    *status = ret;
    if (ret >= 0)
        memcpy(par->extradata, data, size);
    return true;
}

bool ff_vive_ogg_spx_clock(uint64_t context, uint64_t rate)
{
    avpriv_set_pts_info(((SpeexStream *)(uintptr_t)context)->stream, 64, 1, rate);
    return true;
}

bool ff_vive_ogg_spx_comment(uint64_t context, const uint8_t *data, size_t size)
{
    SpeexStream *job = (SpeexStream *)(uintptr_t)context;
    ff_vorbis_stream_comment(job->format, job->stream, data, size);
    return true;
}

bool ff_vive_ogg_spx_sequence(uint64_t context, uint64_t value)
{
    struct speex_params *spx = ((SpeexStream *)(uintptr_t)context)->ogg->private;
    spx->seq = value;
    return true;
}

bool ff_vive_ogg_spx_warning(uint64_t context, uint64_t kind, uint64_t a, uint64_t b)
{
    static const char *const errors[] = {
        "speex packet too small\n", "Invalid sample rate %d\n",
        "invalid channel count. Speex must be mono or stereo.\n",
        "invalid packet_size, frames_per_packet %d %d\n",
    };
    av_log(((SpeexStream *)(uintptr_t)context)->format, AV_LOG_ERROR, errors[kind - 3], (int32_t)a, (int32_t)b);
    return true;
}

static int speex_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    SpeexStream job = { s, s->streams[idx], &ogg->streams[idx] };
    struct speex_params *spx = job.ogg->private;
    uint64_t status;
    return vive_ogg_speex_read((uintptr_t)&job, job.ogg->buf + job.ogg->pstart, job.ogg->psize,
                               !!spx, spx ? spx->seq : 0, AVERROR_INVALIDDATA, AVERROR(ENOMEM),
                               &status) ? (int)status : AVERROR_INVALIDDATA;
}

static int speex_packet(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    struct speex_params *spx = os->private;
    uint64_t pts, dts, final, duration;
    if (!vive_ogg_speex_timing(os->segments, os->nsegs, os->granule, os->lastpts, os->lastdts,
                               !!(os->flags & OGG_FLAG_EOS), os->segp == os->nsegs,
                               spx->packet_size, (uint32_t)spx->final_packet_duration,
                               &pts, &dts, &final, &duration))
        return AVERROR_INVALIDDATA;
    os->lastpts = pts;
    os->lastdts = dts;
    spx->final_packet_duration = final;
    os->pduration = duration;
    return 0;
}
