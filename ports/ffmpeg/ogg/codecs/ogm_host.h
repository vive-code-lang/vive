/* SPDX-License-Identifier: MIT */
enum { OGM_DATA, OGM_SKIP, OGM_VIDEO, OGM_AUDIO, OGM_TEXT, OGM_COMMENT, OGM_INVALID };

static int ogm_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = ogg->streams + idx;
    uint8_t *data = os->buf + os->pstart;
    AVStream *st = s->streams[idx];
    FFStream *sti = ffstream(st);
    AVCodecParameters *par = st->codecpar;
    uint64_t kind, tag, at, size, num, den, rate, first, second, bad, mode, aac;
    int ret;
    if (!vive_ogg_ogm_header(data, os->psize, &kind, &tag, &at, &size))
        return AVERROR_INVALIDDATA;
    switch (kind) {
    case OGM_DATA: return 0;
    case OGM_SKIP: return 1;
    case OGM_COMMENT:
        if (size)
            ff_vorbis_stream_comment(s, st, data + at, size);
        return 1;
    case OGM_VIDEO:
        par->codec_type = AVMEDIA_TYPE_VIDEO;
        par->codec_id = ff_codec_get_id(ff_codec_bmp_tags, tag);
        par->codec_tag = tag;
        break;
    case OGM_TEXT:
        par->codec_type = AVMEDIA_TYPE_SUBTITLE;
        par->codec_id = AV_CODEC_ID_TEXT;
        break;
    case OGM_AUDIO:
        if (!vive_ogg_ogm_audio_tag(data + at, size, &tag))
            return AVERROR_INVALIDDATA;
        par->codec_type = AVMEDIA_TYPE_AUDIO;
        par->codec_id = ff_codec_get_id(ff_codec_wav_tags, tag);
        break;
    }
    if (!vive_ogg_ogm_parser(kind, par->codec_id, AV_CODEC_ID_MPEG4, AV_CODEC_ID_AAC,
                             sti->need_parsing, AVSTREAM_PARSE_HEADERS, AVSTREAM_PARSE_FULL,
                             &mode, &aac))
        return AVERROR_INVALIDDATA;
    sti->need_parsing = mode;
    if (!vive_ogg_ogm_clock(data, os->psize, kind, &num, &den, &rate)) {
        av_log(s, AV_LOG_ERROR, "Invalid timing values.\n");
        return AVERROR_INVALIDDATA;
    }
    if (!vive_ogg_ogm_format(data, os->psize, kind, aac,
                              &first, &second, &at, &size, &bad))
        return AVERROR_INVALIDDATA;
    if (kind == OGM_VIDEO) {
        par->width = first;
        par->height = second;
    } else {
        par->ch_layout.nb_channels = first;
        par->bit_rate = second;
        par->sample_rate = rate;
    }
    avpriv_set_pts_info(st, 64, num, den);
    if (bad)
        return AVERROR_INVALIDDATA;
    if (size) {
        if ((ret = ff_alloc_extradata(par, size)) < 0)
            return ret;
        memcpy(par->extradata, data + at, size);
    }
    sti->need_context_update = 1;
    return 1;
}

static int ogm_dshow_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = ogg->streams + idx;
    AVStream *st = s->streams[idx];
    AVCodecParameters *par = st->codecpar;
    uint64_t kind, tag, first, second, clock, value;
    if (!vive_ogg_ogm_dshow(os->buf + os->pstart, os->psize, &kind, &tag, &first,
                            &second, &clock, &value) || kind == OGM_INVALID)
        return AVERROR_INVALIDDATA;
    if (kind == OGM_VIDEO) {
        par->codec_type = AVMEDIA_TYPE_VIDEO;
        par->codec_id = ff_codec_get_id(ff_codec_bmp_tags, tag);
        par->width = first;
        par->height = second;
        avpriv_set_pts_info(st, 64, clock, value);
    } else if (kind == OGM_AUDIO) {
        par->codec_type = AVMEDIA_TYPE_AUDIO;
        par->codec_id = ff_codec_get_id(ff_codec_wav_tags, tag);
        par->ch_layout.nb_channels = first;
        par->sample_rate = second;
        par->bit_rate = value;
    }
    return kind != OGM_DATA;
}

static int ogm_packet(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = ogg->streams + idx;
    uint64_t bytes, flags, duration, invalid;
    if (!vive_ogg_ogm_packet(os->buf + os->pstart, os->psize, os->pflags, AV_PKT_FLAG_KEY,
                             os->pduration, &bytes, &flags, &duration, &invalid))
        return AVERROR_INVALIDDATA;
    os->pflags = flags;
    if (invalid)
        return AVERROR_INVALIDDATA;
    os->pstart += bytes;
    os->psize -= bytes;
    os->pduration = duration;
    return 0;
}
