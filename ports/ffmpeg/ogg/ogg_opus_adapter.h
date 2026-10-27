/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in oggparseopus.c when the checked callback is configured. */
static int opus_packet(AVFormatContext *avf, int idx)
{
    struct ogg *ogg = avf->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    struct oggopus_private *priv = os->private;
    AVStream *st = avf->streams[idx];
    uint8_t *packet = os->buf + os->pstart;
    int eos = !!(os->flags & OGG_FLAG_EOS);
    uint64_t kind, coded, anchor, corrupt, pts, next, duration, trim, origin;
    int ret;

    if (!vive_ogg_opus_kind(packet, os->psize, os->granule, &kind))
        return AVERROR_BUG;
    switch (kind) {
    case 1:
        return parse_opus_header(avf, st, os, priv, packet, os->psize);
    case 2:
        ret = ff_vorbis_update_metadata(avf, st, packet + 8, os->psize - 8);
        if (ret < 0)
            return ret;
        priv->need_comments = 0;
        return 1;
    case 4:
        av_log(avf, AV_LOG_ERROR, "Unsupported huge granule pos %"PRId64"\n", os->granule);
        return AVERROR_INVALIDDATA;
    case 3:
        return AVERROR_INVALIDDATA;
    }

    if (!vive_ogg_opus_anchor(packet, os->bufpos - os->pstart, os->psize,
                              os->segments + os->segp, os->nsegs - os->segp,
                              os->granule, os->lastpts, eos, &coded, &anchor, &corrupt))
        return AVERROR_INVALIDDATA;
    if (corrupt) {
        os->pflags |= AV_PKT_FLAG_CORRUPT;
        return 0;
    }
    if (!vive_ogg_opus_clock(anchor, priv->cur_dts, coded, os->granule, eos,
                             priv->pre_skip, st->start_time, &pts, &next, &duration,
                             &trim, &origin))
        return AVERROR_BUG;
    st->start_time = (int64_t)origin;
    if (anchor != (uint64_t)AV_NOPTS_VALUE)
        os->lastdts = os->lastpts = (int64_t)pts;
    priv->cur_dts = (int64_t)next;
    os->pduration = duration;
    if (trim) {
        os->end_trimming = trim;
        av_log(avf, AV_LOG_DEBUG, "Last packet was truncated to %d due to end trimming.\n",
               os->pduration);
    }
    return 0;
}
