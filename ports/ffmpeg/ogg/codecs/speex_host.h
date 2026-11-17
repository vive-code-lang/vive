/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int speex_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    struct speex_params *spx = os->private;
    AVStream *st = s->streams[idx];
    AVCodecParameters *par = st->codecpar;
    const uint8_t *p = os->buf + os->pstart;
    uint64_t action, next, rate, channels, frame, frames, size;
    int ret;

    if (!spx) {
        spx = av_mallocz(sizeof(*spx));
        if (!spx)
            return AVERROR(ENOMEM);
        os->private = spx;
    }
    if (!vive_ogg_speex_header(p, os->psize, spx->seq, &action, &next, &rate,
                               &channels, &frame, &frames, &size))
        return AVERROR_INVALIDDATA;
    if (!action)
        return 0;
    if (action == 2) {
        ff_vorbis_stream_comment(s, st, p, os->psize);
    } else {
        par->codec_type = AVMEDIA_TYPE_AUDIO;
        par->codec_id = AV_CODEC_ID_SPEEX;
        if (action == 3) {
            av_log(s, AV_LOG_ERROR, "speex packet too small\n");
            return AVERROR_INVALIDDATA;
        }
        par->sample_rate = (int32_t)rate;
        if (action == 4) {
            av_log(s, AV_LOG_ERROR, "Invalid sample rate %d\n", par->sample_rate);
            return AVERROR_INVALIDDATA;
        }
        if (action == 5) {
            av_log(s, AV_LOG_ERROR, "invalid channel count. Speex must be mono or stereo.\n");
            return AVERROR_INVALIDDATA;
        }
        av_channel_layout_default(&par->ch_layout, channels);
        if (action == 6) {
            av_log(s, AV_LOG_ERROR, "invalid packet_size, frames_per_packet %d %d\n", (int32_t)frame, (int32_t)frames);
            spx->packet_size = 0;
            return AVERROR_INVALIDDATA;
        }
        spx->packet_size = size;
        if ((ret = ff_alloc_extradata(par, os->psize)) < 0)
            return ret;
        memcpy(par->extradata, p, par->extradata_size);
        avpriv_set_pts_info(st, 64, 1, par->sample_rate);
    }
    spx->seq = next;
    return 1;
}

static int speex_packet(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    struct speex_params *spx = os->private;
    uint64_t anchored, stamp, final, duration;

    if (!vive_ogg_speex_packet(os->segments, os->nsegs, os->granule, os->lastpts,
                               !!(os->flags & OGG_FLAG_EOS), os->segp == os->nsegs,
                               spx->packet_size, (uint32_t)spx->final_packet_duration,
                               &anchored, &stamp, &final, &duration))
        return AVERROR_INVALIDDATA;
    if (anchored)
        os->lastpts = os->lastdts = (int64_t)stamp;
    spx->final_packet_duration = (int32_t)final;
    os->pduration = duration;
    return 0;
}
