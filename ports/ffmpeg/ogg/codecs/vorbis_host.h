/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included by libavformat/oggparsevorbis.c after its metadata helpers. */
static int vive_vorbis_ident(AVFormatContext *s, AVStream *st, const uint8_t *p,
                             unsigned size, uint64_t *small, uint64_t *large)
{
    AVCodecParameters *par = st->codecpar;
    uint64_t action, channels, rate, bitrate;
    if (!vive_ogg_vorbis_ident(p, size, par->ch_layout.nb_channels, par->sample_rate,
                               &action, &channels, &rate, &bitrate, small, large))
        return AVERROR_INVALIDDATA;
    if (action) {
        av_log(s, AV_LOG_ERROR, "%s change is not supported\n", action == 1 ? "Channel" : "Sample rate");
        return AVERROR_PATCHWELCOME;
    }
    par->ch_layout.nb_channels = channels;
    par->bit_rate = bitrate;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_id = AV_CODEC_ID_VORBIS;
    if (rate) {
        par->sample_rate = rate;
        avpriv_set_pts_info(st, 64, 1, rate);
    }
    return 1;
}

static int vive_vorbis_extra(uint8_t **dst, uint8_t *const packet[3],
                             const unsigned len[3], int chained)
{
    uint64_t bytes, used;
    if (!vive_ogg_vorbis_extra_size(len[0], len[1], len[2], chained, &bytes))
        return AVERROR_INVALIDDATA;
    uint8_t *data = av_mallocz(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!data)
        return AVERROR(ENOMEM);
    if (!vive_ogg_vorbis_extra(data, bytes, packet[0], len[0], packet[1], len[1],
                               packet[2], len[2], chained, &used)) {
        av_free(data);
        return AVERROR_INVALIDDATA;
    }
    av_freep(dst);
    *dst = data;
    return used;
}

static int vorbis_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    AVStream *st = s->streams[idx];
    const uint8_t *packet = os->buf + os->pstart;
    struct oggvorbis_private *p = os->private;
    uint64_t action;
    int ret;

    if (!p && !(p = os->private = av_mallocz(sizeof(*p))))
        return AVERROR(ENOMEM);
    unsigned pending = !!p->packet[0] | (!!p->packet[1] << 1) | (!!p->packet[2] << 2);
    if (!vive_ogg_vorbis_header(packet, os->bufpos - os->pstart, os->psize,
                                pending, !!p->count, &action))
        return AVERROR_INVALIDDATA;
    if (!action)
        return 0;
    if (action == 4) {
        av_log(s, AV_LOG_VERBOSE, "Ignoring packet with unknown type %d\n", packet[0]);
        return 1;
    }

    p->packet[action - 1] = av_memdup(packet, os->psize);
    if (!p->packet[action - 1])
        return AVERROR(ENOMEM);
    p->len[action - 1] = os->psize;
    if (action == 1)
        return vive_vorbis_ident(s, st, packet, os->psize, &p->small, &p->large);
    if (action == 2) {
        if (vorbis_update_metadata(s, idx) >= 0 && p->len[1] > 10) {
            uint64_t kept;
            if ((ret = ff_replaygain_export(st, st->metadata)) < 0)
                return ret;
            if (!vive_ogg_vorbis_comment_trim(p->packet[1], p->len[1], &kept))
                return AVERROR_INVALIDDATA;
            p->len[1] = kept;
        }
        return 1;
    }

    if (p->count || st->codecpar->extradata)
        return AVERROR_INVALIDDATA;
    ret = vive_vorbis_extra(&st->codecpar->extradata, p->packet, p->len, 0);
    if (ret < 0)
        return ret;
    st->codecpar->extradata_size = ret;
    bool valid = vive_ogg_vorbis_modes(p->packet[0], p->len[0], p->packet[2], p->len[2],
                                       p->small, p->large, &p->count, &p->long_modes,
                                       &p->mode_mask, &p->prev_mask, &p->previous);
    for (int i = 0; i < 3; i++)
        av_freep(&p->packet[i]);
    if (!valid) {
        av_freep(&st->codecpar->extradata);
        st->codecpar->extradata_size = 0;
        return AVERROR_UNKNOWN;
    }
    return 1;
}

static int vive_vorbis_store(uint8_t **slot, int *size, const struct ogg_stream *os)
{
    int ret = av_reallocp(slot, os->psize);
    if (ret < 0)
        return ret;
    memcpy(*slot, os->buf + os->pstart, os->psize);
    *size = os->psize;
    return 0;
}

static int vive_vorbis_replace(AVFormatContext *s, AVStream *st, struct ogg_stream *os,
                               struct oggvorbis_private *p, uint64_t flags)
{
    uint64_t small, large;
    int ret;
    if (flags & VORBIS_FLAG_HEADER) {
        ret = vive_vorbis_ident(s, st, os->buf + os->pstart, os->psize, &small, &large);
        if (ret < 0 || (ret = vive_vorbis_store(&p->header, &p->header_size, os)) < 0)
            return ret;
    }
    if (flags & VORBIS_FLAG_COMMENT) {
        ret = vorbis_update_metadata(s, st->index);
        if (ret < 0 || (ret = vive_vorbis_store(&p->comment, &p->comment_size, os)) < 0)
            return ret;
        flags = 0;
    }
    if ((flags & VORBIS_FLAG_SETUP) && (ret = vive_vorbis_store(&p->setup, &p->setup_size, os)) < 0)
        return ret;
    if (p->header && p->comment && p->setup) {
        uint8_t *items[] = { p->header, p->comment, p->setup };
        unsigned sizes[] = { p->header_size, p->comment_size, p->setup_size };
        ret = vive_vorbis_extra(&os->new_extradata, items, sizes, 1);
        if (ret < 0)
            return ret;
        os->new_extradata_size = ret;
        av_freep(&p->header);
        av_freep(&p->comment);
        av_freep(&p->setup);
        p->header_size = p->comment_size = p->setup_size = 0;
    }
    return 1;
}

static int vorbis_packet(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[idx];
    struct oggvorbis_private *p = os->private;
    AVStream *st = s->streams[idx];
    uint8_t *packet = os->buf + os->pstart;
    uint64_t active, anchor, corrupt, comments, carry, origin, length, duration, flags, final, sum, trim;
    int eos = !!(os->flags & OGG_FLAG_EOS), skip = 0;

    if (!p->count)
        return AVERROR_INVALIDDATA;
    if (!vive_ogg_vorbis_anchor(packet, os->bufpos - os->pstart, os->psize,
                                os->segments + os->segp, os->nsegs - os->segp,
                                os->granule, os->lastpts, eos, p->count, p->long_modes,
                                p->mode_mask, p->prev_mask, p->small, p->large,
                                st->start_time, st->duration, p->suffix, sizeof(p->suffix), os->serial,
                                os->page_pos, os->segp, os->pstart, &active, &anchor, &corrupt,
                                &comments, &carry, &origin, &length))
        return AVERROR_INVALIDDATA;
    if (corrupt) {
        os->pflags |= AV_PKT_FLAG_CORRUPT;
        return 0;
    }
    if (active) {
        for (uint64_t i = 0; i < comments; i++)
            vorbis_update_metadata(s, idx);
        os->lastpts = os->lastdts = anchor;
        st->start_time = origin;
        st->duration = length;
        p->final_pts = AV_NOPTS_VALUE;
        p->previous = p->small;
    }
    if (os->psize) {
        if (!vive_ogg_vorbis_frame(*packet, p->count, p->long_modes, p->mode_mask, p->prev_mask,
                                   p->small, p->large, p->previous, carry, &duration, &p->previous, &flags)) {
            os->pflags |= AV_PKT_FLAG_CORRUPT;
            return 0;
        }
        if (flags && (skip = vive_vorbis_replace(s, st, os, p, flags)) < 0)
            return skip;
        os->pduration = duration;
    }
    if (!eos)
        return skip;
    if (!vive_ogg_vorbis_final(eos, os->lastpts, os->segp == os->nsegs, os->granule,
                               p->final_pts, p->final_duration, os->pduration, os->end_trimming,
                               &final, &sum, &duration, &trim))
        return AVERROR_INVALIDDATA;
    p->final_pts = final;
    p->final_duration = (int64_t)sum;
    os->pduration = duration;
    os->end_trimming = trim;
    return skip;
}
