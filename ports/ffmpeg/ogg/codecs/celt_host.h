/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct CeltStream {
    AVFormatContext *format;
    AVStream *stream;
    struct ogg_stream *ogg;
} CeltStream;

bool ff_vive_celt_allocate(uint64_t *address)
{
    *address = (uintptr_t)av_malloc(sizeof(struct oggcelt_private));
    return true;
}

bool ff_vive_celt_release(uint64_t address)
{
    av_free((void *)(uintptr_t)address);
    return true;
}

bool ff_vive_celt_extra(uint64_t context, uint64_t *status)
{
    CeltStream *job = (CeltStream *)(uintptr_t)context;
    *status = ff_alloc_extradata(job->stream->codecpar, 8);
    return true;
}

bool ff_vive_celt_fields(uint64_t context, uint64_t rate, uint64_t channels, uint64_t config)
{
    AVCodecParameters *par = ((CeltStream *)(uintptr_t)context)->stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_id = AV_CODEC_ID_CELT;
    par->sample_rate = rate;
    par->ch_layout.nb_channels = channels;
    AV_WL64(par->extradata, config);
    return true;
}

bool ff_vive_celt_clock(uint64_t context, uint64_t rate)
{
    avpriv_set_pts_info(((CeltStream *)(uintptr_t)context)->stream, 64, 1, rate);
    return true;
}

bool ff_vive_celt_attach(uint64_t context, uint64_t address)
{
    ((CeltStream *)(uintptr_t)context)->ogg->private = (void *)(uintptr_t)address;
    return true;
}

bool ff_vive_celt_advance(uint64_t address, uint64_t count)
{
    ((struct oggcelt_private *)(uintptr_t)address)->extra_headers_left = (int32_t)count;
    return true;
}

bool ff_vive_celt_comments(uint64_t context, const uint8_t *packet, size_t size)
{
    CeltStream *job = (CeltStream *)(uintptr_t)context;
    ff_vorbis_stream_comment(job->format, job->stream, packet, size);
    return true;
}

static int celt_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    CeltStream job = { s, s->streams[idx], &ogg->streams[idx] };
    struct oggcelt_private *priv = job.ogg->private;
    uint64_t result;
    return vive_ogg_celt_read((uintptr_t)&job, job.ogg->buf + job.ogg->pstart, job.ogg->psize,
                              (uintptr_t)priv, priv ? priv->extra_headers_left : 0, AVERROR(ENOMEM),
                              &result) ? (int)result : AVERROR_INVALIDDATA;
}
