/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Ogg FLAC mappings, Copyright (c) 2005 Matthieu Castet. */
#include "vive_ogg_flac.h"

typedef struct FFViveOggFlac {
    AVFormatContext *format;
    AVStream *stream;
    struct ogg_stream *ogg;
    AVCodecParserContext *parser;
    AVCodecContext *decoder;
} FFViveOggFlac;

static FFViveOggFlac ogf_job(AVFormatContext *s, int index)
{
    struct ogg *ogg = s->priv_data;
    return (FFViveOggFlac){ s, s->streams[index], &ogg->streams[index] };
}

static FFViveOggFlac *ogf(uint64_t job)
{
    return (FFViveOggFlac *)(uintptr_t)job;
}

static void ogf_codec(AVStream *st)
{
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = AV_CODEC_ID_FLAC;
}

bool ff_vive_ogf_info(uint64_t raw, const uint8_t *data, size_t size, uint64_t *status)
{
    AVStream *st = ogf(raw)->stream;
    ogf_codec(st);
    ffstream(st)->need_parsing = AVSTREAM_PARSE_HEADERS;
    int ret = ff_alloc_extradata(st->codecpar, size);
    if (ret >= 0)
        memcpy(st->codecpar->extradata, data, size);
    *status = ret;
    return true;
}

bool ff_vive_ogf_clock(uint64_t raw, uint64_t rate)
{
    avpriv_set_pts_info(ogf(raw)->stream, 64, 1, rate);
    return true;
}

bool ff_vive_ogf_comments(uint64_t raw, const uint8_t *data, size_t size)
{
    FFViveOggFlac *j = ogf(raw);
    ff_vorbis_stream_comment(j->format, j->stream, data, size);
    return true;
}

bool ff_vive_ogf_update(uint64_t raw, const uint8_t *data, size_t size, uint64_t *status)
{
    FFViveOggFlac *j = ogf(raw);
    *status = ff_vorbis_update_metadata(j->format, j->stream, data, size);
    return true;
}

bool ff_vive_ogf_open_parser(uint64_t raw)
{
    FFViveOggFlac *j = ogf(raw);
    j->parser = av_parser_init(AV_CODEC_ID_FLAC);
    return j->parser != NULL;
}

bool ff_vive_ogf_open_decoder(uint64_t raw)
{
    FFViveOggFlac *j = ogf(raw);
    ogf_codec(j->stream);
    j->decoder = avcodec_alloc_context3(NULL);
    return j->decoder != NULL;
}

bool ff_vive_ogf_parameters(uint64_t raw, uint64_t *status)
{
    FFViveOggFlac *j = ogf(raw);
    *status = avcodec_parameters_to_context(j->decoder, j->stream->codecpar);
    return true;
}

bool ff_vive_ogf_parse(uint64_t raw, uint64_t *rate)
{
    FFViveOggFlac *j = ogf(raw);
    uint8_t *output;
    int size;
    j->parser->flags = PARSER_FLAG_COMPLETE_FRAMES;
    av_parser_parse2(j->parser, j->decoder, &output, &size,
                     j->ogg->buf + j->ogg->pstart, j->ogg->psize,
                     AV_NOPTS_VALUE, AV_NOPTS_VALUE, -1);
    *rate = j->decoder->sample_rate;
    return true;
}

bool ff_vive_ogf_free_parser(uint64_t raw)
{
    av_parser_close(ogf(raw)->parser);
    return true;
}

bool ff_vive_ogf_free_decoder(uint64_t raw)
{
    avcodec_free_context(&ogf(raw)->decoder);
    return true;
}

static int flac_header(AVFormatContext *s, int index)
{
    FFViveOggFlac j = ogf_job(s, index);
    const uint8_t *data = j.ogg->buf + j.ogg->pstart;
    uint64_t status;
    if (!vive_ogg_flac_mapping_header((uintptr_t)&j, data, j.ogg->psize, data[0],
                                      AVERROR_INVALIDDATA, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}

static int flac_packet(AVFormatContext *s, int index)
{
    FFViveOggFlac j = ogf_job(s, index);
    uint64_t status;
    if (!vive_ogg_flac_mapping_packet((uintptr_t)&j, j.ogg->buf + j.ogg->pstart,
                                      j.ogg->psize, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}

static int old_flac_header(AVFormatContext *s, int index)
{
    FFViveOggFlac j = ogf_job(s, index);
    uint64_t status;
    if (!vive_ogg_flac_mapping_legacy((uintptr_t)&j, AVERROR(ENOMEM), &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
