/* SPDX-License-Identifier: MIT */
typedef struct OgmStream {
    AVFormatContext *format;
    AVStream *stream;
} OgmStream;

bool ff_vive_ogm_comment(uint64_t context, const uint8_t *data, size_t size)
{
    OgmStream *job = (OgmStream *)(uintptr_t)context;
    ff_vorbis_stream_comment(job->format, job->stream, data, size);
    return true;
}

bool ff_vive_ogm_video(uint64_t context, uint64_t tag, uint64_t *id)
{
    AVCodecParameters *par = ((OgmStream *)(uintptr_t)context)->stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_VIDEO;
    *id = par->codec_id = ff_codec_get_id(ff_codec_bmp_tags, tag);
    return true;
}

bool ff_vive_ogm_audio(uint64_t context, uint64_t tag, uint64_t *id)
{
    AVCodecParameters *par = ((OgmStream *)(uintptr_t)context)->stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    *id = par->codec_id = ff_codec_get_id(ff_codec_wav_tags, tag);
    return true;
}

bool ff_vive_ogm_text(uint64_t context, uint64_t *id)
{
    AVCodecParameters *par = ((OgmStream *)(uintptr_t)context)->stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_SUBTITLE;
    *id = par->codec_id = AV_CODEC_ID_TEXT;
    return true;
}

bool ff_vive_ogm_tag(uint64_t context, uint64_t tag)
{
    ((OgmStream *)(uintptr_t)context)->stream->codecpar->codec_tag = tag;
    return true;
}

bool ff_vive_ogm_parser(uint64_t context, uint64_t mode)
{
    ffstream(((OgmStream *)(uintptr_t)context)->stream)->need_parsing = mode;
    return true;
}

bool ff_vive_ogm_invalid_clock(uint64_t context)
{
    av_log(((OgmStream *)(uintptr_t)context)->format, AV_LOG_ERROR, "Invalid timing values.\n");
    return true;
}

bool ff_vive_ogm_clock(uint64_t context, uint64_t num, uint64_t den)
{
    avpriv_set_pts_info(((OgmStream *)(uintptr_t)context)->stream, 64, num, den);
    return true;
}

bool ff_vive_ogm_dimensions(uint64_t context, uint64_t width, uint64_t height)
{
    AVCodecParameters *par = ((OgmStream *)(uintptr_t)context)->stream->codecpar;
    par->width = width;
    par->height = height;
    return true;
}

bool ff_vive_ogm_sound(uint64_t context, uint64_t channels, uint64_t bitrate, uint64_t rate)
{
    AVCodecParameters *par = ((OgmStream *)(uintptr_t)context)->stream->codecpar;
    par->ch_layout.nb_channels = channels;
    par->bit_rate = bitrate;
    par->sample_rate = rate;
    return true;
}

bool ff_vive_ogm_extra(uint64_t context, const uint8_t *data, size_t size, uint64_t *code)
{
    AVCodecParameters *par = ((OgmStream *)(uintptr_t)context)->stream->codecpar;
    int ret = ff_alloc_extradata(par, size);
    *code = ret;
    if (ret >= 0)
        memcpy(par->extradata, data, size);
    return true;
}

bool ff_vive_ogm_update(uint64_t context)
{
    ffstream(((OgmStream *)(uintptr_t)context)->stream)->need_context_update = 1;
    return true;
}

static int ogm_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    OgmStream job = { s, s->streams[idx] };
    uint64_t status;
    return vive_ogg_ogm_read((uintptr_t)&job, os->buf + os->pstart, os->psize, job.stream->codecpar->codec_id,
                             ffstream(job.stream)->need_parsing, AV_CODEC_ID_MPEG4, AV_CODEC_ID_AAC,
                             AVSTREAM_PARSE_HEADERS, AVSTREAM_PARSE_FULL, AVERROR_INVALIDDATA,
                             &status) ? (int)status : AVERROR_INVALIDDATA;
}

static int ogm_dshow_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    OgmStream job = { s, s->streams[idx] };
    uint64_t status;
    return vive_ogg_ogm_read_dshow((uintptr_t)&job, os->buf + os->pstart, os->psize, AVERROR_INVALIDDATA,
                                   &status) ? (int)status : AVERROR_INVALIDDATA;
}
static int ogm_packet(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    uint64_t code, start, size, flags, duration;
    if (!vive_ogg_ogm_payload(os->buf + os->pstart, os->psize, os->pstart, os->pflags,
                              AV_PKT_FLAG_KEY, os->pduration, AVERROR_INVALIDDATA,
                              &code, &start, &size, &flags, &duration))
        return AVERROR_INVALIDDATA;
    os->pstart = start;
    os->psize = size;
    os->pflags = flags;
    os->pduration = duration;
    return (int)code;
}
