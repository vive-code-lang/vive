/* SPDX-License-Identifier: LGPL-2.1-or-later */
static uint64_t checked_ogg_gptopts(AVFormatContext *s, int idx, uint64_t gp, int64_t *dts)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    uint64_t converted = gp, stamp, invalid;
    if (os->codec && os->codec->gptopts)
        converted = os->codec->gptopts(s, idx, gp, dts);
    else if (dts)
        *dts = (int64_t)gp;
    if (!vive_ogg_clock_granule(converted, &stamp, &invalid))
        return AV_NOPTS_VALUE;
    if (invalid)
        av_log(s, AV_LOG_ERROR, "invalid pts %"PRId64"\n", (int64_t)converted);
    return stamp;
}

static int64_t ogg_calc_pts(AVFormatContext *s, int idx, int64_t *dts)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    uint64_t route, pts, prior_dts, clear, remaining;
    if (!vive_ogg_clock_take(os->lastpts, os->lastdts, os->granule, os->page_end,
                             os->codec && os->codec->granule_is_start,
                             &route, &pts, &prior_dts, &clear, &remaining))
        return AV_NOPTS_VALUE;
    os->lastpts = os->lastdts = (int64_t)clear;
    if (dts)
        *dts = (int64_t)prior_dts;
    if (route == 1)
        pts = checked_ogg_gptopts(s, idx, os->granule, dts);
    else if (route == 2)
        os->lastpts = checked_ogg_gptopts(s, idx, os->granule, &os->lastdts);
    os->granule = remaining;
    return (int64_t)pts;
}

static void ogg_validate_keyframe(AVFormatContext *s, int idx, int pstart, int psize)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    uint64_t flags, changed;
    if (!vive_ogg_clock_key(os->buf + pstart, psize, s->streams[idx]->codecpar->codec_id,
                            AV_CODEC_ID_THEORA, AV_CODEC_ID_VP8, (uint32_t)os->pflags,
                            AV_PKT_FLAG_KEY, &flags, &changed))
        return;
    if (changed) {
        os->pflags = flags;
        av_log(s, AV_LOG_WARNING, "Broken file, %skeyframe not correctly marked.\n",
               (os->pflags & AV_PKT_FLAG_KEY) ? "" : "non-");
    }
}

