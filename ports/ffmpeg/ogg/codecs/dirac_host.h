/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct DiracStream {
    AVFormatContext *format;
    AVStream *stream;
    AVDiracSeqHeader *sequence;
} DiracStream;

bool ff_vive_ogg_dirac_parse(uint64_t context, const uint8_t *data, size_t size, uint64_t *status)
{
    DiracStream *job = (DiracStream *)(uintptr_t)context;
    *status = av_dirac_parse_sequence_header(&job->sequence, data, size, job->format);
    return true;
}

bool ff_vive_ogg_dirac_release(uint64_t context)
{
    av_freep(&((DiracStream *)(uintptr_t)context)->sequence);
    return true;
}

bool ff_vive_ogg_dirac_details(uint64_t context, uint64_t *num, uint64_t *den)
{
    AVDiracSeqHeader *seq = ((DiracStream *)(uintptr_t)context)->sequence;
    *num = seq->framerate.num;
    *den = seq->framerate.den;
    return true;
}

bool ff_vive_ogg_dirac_identify(uint64_t context)
{
    AVCodecParameters *par = ((DiracStream *)(uintptr_t)context)->stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_VIDEO;
    par->codec_id = AV_CODEC_ID_DIRAC;
    return true;
}

bool ff_vive_ogg_dirac_fields(uint64_t context, uint64_t *valid_sar)
{
    DiracStream *job = (DiracStream *)(uintptr_t)context;
    AVDiracSeqHeader *dsh = job->sequence;
    AVCodecParameters *par = job->stream->codecpar;
    par->width = dsh->width;
    par->height = dsh->height;
    par->format = dsh->pix_fmt;
    par->color_range = dsh->color_range;
    par->color_trc = dsh->color_trc;
    par->color_primaries = dsh->color_primaries;
    par->color_space = dsh->colorspace;
    par->profile = dsh->profile;
    par->level = dsh->level;
    *valid_sar = av_image_check_sar(par->width, par->height, dsh->sample_aspect_ratio) >= 0;
    return true;
}

bool ff_vive_ogg_dirac_aspect(uint64_t context)
{
    DiracStream *job = (DiracStream *)(uintptr_t)context;
    job->stream->sample_aspect_ratio = job->sequence->sample_aspect_ratio;
    return true;
}

bool ff_vive_ogg_dirac_clock(uint64_t context, uint64_t num, uint64_t den)
{
    avpriv_set_pts_info(((DiracStream *)(uintptr_t)context)->stream, 64, num, den);
    return true;
}

static int dirac_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    DiracStream job = { s, s->streams[idx] };
    uint64_t status;
    return vive_ogg_dirac_read((uintptr_t)&job, os->buf + os->pstart, os->psize,
                               job.stream->codecpar->codec_id == AV_CODEC_ID_DIRAC,
                               AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_INVALIDDATA;
}

static int old_dirac_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    DiracStream job = { s, s->streams[idx] };
    const uint8_t *data = os->buf + os->pstart;
    uint64_t status;
    /* The padded 16-byte view can extend into the following lace. */
    return vive_ogg_dirac_read_old((uintptr_t)&job, data, os->psize, data, 16,
                                   &status) ? (int)status : AVERROR_INVALIDDATA;
}

static uint64_t dirac_gptopts(AVFormatContext *s, int idx, uint64_t gp, int64_t *dts_out)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = ogg->streams + idx;
    uint64_t pts, dts, flags;
    if (!vive_ogg_dirac_granule(gp, os->pflags, AV_PKT_FLAG_KEY, &pts, &dts, &flags))
        return AV_NOPTS_VALUE;
    os->pflags = flags;
    if (dts_out)
        *dts_out = (int64_t)dts;
    return pts;
}

static uint64_t old_dirac_gptopts(AVFormatContext *s, int idx, uint64_t gp, int64_t *dts)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = ogg->streams + idx;
    uint64_t pts, flags;
    if (!vive_ogg_dirac_old_granule(gp, os->pflags, AV_PKT_FLAG_KEY, &pts, &flags))
        return AV_NOPTS_VALUE;
    os->pflags = flags;
    return pts;
}
