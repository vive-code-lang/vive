/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int dirac_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = ogg->streams + idx;
    AVStream *st = s->streams[idx];
    AVCodecParameters *par = st->codecpar;
    AVDiracSeqHeader *dsh;
    uint64_t status, offset, size, num, den;
    int ret;

    if (!vive_ogg_dirac_header(os->buf + os->pstart, os->psize, par->codec_id == AV_CODEC_ID_DIRAC,
                               &status, &offset, &size) || status == 2)
        return AVERROR_INVALIDDATA;
    if (!status)
        return 0;
    ret = av_dirac_parse_sequence_header(&dsh, os->buf + os->pstart + offset, size, s);
    if (ret < 0)
        return ret;
    if (!vive_ogg_dirac_timebase(dsh->framerate.num, dsh->framerate.den, &num, &den)) {
        av_freep(&dsh);
        return AVERROR_INVALIDDATA;
    }

    par->codec_type = AVMEDIA_TYPE_VIDEO;
    par->codec_id = AV_CODEC_ID_DIRAC;
    par->width = dsh->width;
    par->height = dsh->height;
    par->format = dsh->pix_fmt;
    par->color_range = dsh->color_range;
    par->color_trc = dsh->color_trc;
    par->color_primaries = dsh->color_primaries;
    par->color_space = dsh->colorspace;
    par->profile = dsh->profile;
    par->level = dsh->level;
    if (av_image_check_sar(par->width, par->height, dsh->sample_aspect_ratio) >= 0)
        st->sample_aspect_ratio = dsh->sample_aspect_ratio;
    avpriv_set_pts_info(st, 64, num, den);
    av_freep(&dsh);
    return 1;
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

static int old_dirac_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = ogg->streams + idx;
    AVStream *st = s->streams[idx];
    const uint8_t *packet = os->buf + os->pstart;
    uint64_t header, num, den;
    /* ogg_read_page pads bufpos. The original 16-byte view can span two laces. */
    if (!vive_ogg_dirac_old_header(packet, os->psize, packet, 16, &header, &num, &den))
        return AVERROR_INVALIDDATA;
    if (header) {
        st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
        st->codecpar->codec_id = AV_CODEC_ID_DIRAC;
        avpriv_set_pts_info(st, 64, num, den);
    }
    return header;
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
