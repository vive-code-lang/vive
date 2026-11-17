/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int celt_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = ogg->streams + idx;
    struct oggcelt_private *priv = os->private;
    AVStream *st = s->streams[idx];
    uint8_t *p = os->buf + os->pstart;
    uint64_t action, rate, channels, extra, next;
    int ret;
    if (!vive_ogg_celt_header(p, os->psize, priv ? priv->extra_headers_left : 0,
                              &action, &rate, &channels, &extra, &next))
        return AVERROR_INVALIDDATA;
    if (action == 1) {
        struct oggcelt_private *fresh = av_malloc(sizeof(*fresh));
        if (!fresh)
            return AVERROR(ENOMEM);
        ret = ff_alloc_extradata(st->codecpar, sizeof(extra));
        if (ret < 0) {
            av_free(fresh);
            return ret;
        }
        st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
        st->codecpar->codec_id = AV_CODEC_ID_CELT;
        st->codecpar->sample_rate = rate;
        st->codecpar->ch_layout.nb_channels = channels;
        if (rate)
            avpriv_set_pts_info(st, 64, 1, rate);
        if (priv)
            av_free(fresh);
        else
            priv = fresh;
        os->private = priv;
        priv->extra_headers_left = (int32_t)next;
        AV_WL64(st->codecpar->extradata, extra);
        return 1;
    }
    if (action == 2) {
        ff_vorbis_stream_comment(s, st, p, os->psize);
        priv->extra_headers_left = (int32_t)next;
        return 1;
    }
    return 0;
}
