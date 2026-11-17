/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct VorbisInput {
    AVFormatContext *format;
    AVStream *stream;
    struct ogg_stream *ogg;
    struct oggvorbis_private *priv;
} VorbisInput;

static VorbisInput vorbis_input(AVFormatContext *s, int index)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[index];
    return (VorbisInput){ s, s->streams[index], os, os->private };
}

static uint8_t *vorbis_data(const VorbisInput *v)
{
    return v->ogg->buf + v->ogg->pstart;
}

bool ff_vive_vorbis_state(uint64_t ctx, uint64_t *present)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    *present = v->priv != NULL;
    return true;
}

bool ff_vive_vorbis_open(uint64_t ctx, uint64_t *present)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    v->priv = v->ogg->private = av_mallocz(sizeof(*v->priv));
    *present = !!v->priv;
    return true;
}

bool ff_vive_vorbis_header_action(uint64_t ctx, uint64_t *action)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    struct oggvorbis_private *p = v->priv;
    unsigned pending = !!p->packet[0] | (!!p->packet[1] << 1) | (!!p->packet[2] << 2);
    return vive_ogg_vorbis_header(vorbis_data(v), v->ogg->bufpos - v->ogg->pstart,
                                  v->ogg->psize, pending, !!p->count, action);
}

bool ff_vive_vorbis_unknown(uint64_t ctx)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    av_log(v->format, AV_LOG_VERBOSE, "Ignoring packet with unknown type %d\n", vorbis_data(v)[0]);
    return true;
}

bool ff_vive_vorbis_store_initial(uint64_t ctx, uint64_t slot, uint64_t *success)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    v->priv->packet[slot] = av_memdup(vorbis_data(v), v->ogg->psize);
    *success = !!v->priv->packet[slot];
    if (*success)
        v->priv->len[slot] = v->ogg->psize;
    return true;
}

bool ff_vive_vorbis_ident(uint64_t ctx, uint64_t *issue, uint64_t *channels, uint64_t *rate,
                          uint64_t *bitrate, uint64_t *small, uint64_t *large)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    AVCodecParameters *par = v->stream->codecpar;
    return vive_ogg_vorbis_ident(vorbis_data(v), v->ogg->psize, par->ch_layout.nb_channels,
                                  par->sample_rate, issue, channels, rate, bitrate, small, large);
}

bool ff_vive_vorbis_log_ident(uint64_t ctx, uint64_t issue)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    av_log(v->format, AV_LOG_ERROR, "%s change is not supported\n", issue == 1 ? "Channel" : "Sample rate");
    return true;
}

bool ff_vive_vorbis_set_ident(uint64_t ctx, uint64_t channels, uint64_t bitrate)
{
    AVCodecParameters *p = ((VorbisInput *)(uintptr_t)ctx)->stream->codecpar;
    p->ch_layout.nb_channels = channels;
    p->bit_rate = bitrate;
    p->codec_type = AVMEDIA_TYPE_AUDIO;
    p->codec_id = AV_CODEC_ID_VORBIS;
    return true;
}

bool ff_vive_vorbis_rate(uint64_t ctx, uint64_t rate)
{
    AVStream *s = ((VorbisInput *)(uintptr_t)ctx)->stream;
    s->codecpar->sample_rate = rate;
    avpriv_set_pts_info(s, 64, 1, rate);
    return true;
}

bool ff_vive_vorbis_blocks(uint64_t ctx, uint64_t small, uint64_t large)
{
    struct oggvorbis_private *p = ((VorbisInput *)(uintptr_t)ctx)->priv;
    p->small = small;
    p->large = large;
    return true;
}

bool ff_vive_vorbis_comments(uint64_t ctx, uint64_t offset, uint64_t amount, uint64_t *result)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    *result = ff_vorbis_update_metadata(v->format, v->stream, vorbis_data(v) + offset, amount);
    return true;
}

bool ff_vive_vorbis_replaygain(uint64_t ctx, uint64_t *result)
{
    AVStream *s = ((VorbisInput *)(uintptr_t)ctx)->stream;
    *result = ff_replaygain_export(s, s->metadata);
    return true;
}

bool ff_vive_vorbis_trim(uint64_t ctx)
{
    struct oggvorbis_private *p = ((VorbisInput *)(uintptr_t)ctx)->priv;
    uint64_t kept;
    if (!vive_ogg_vorbis_comment_trim(p->packet[1], p->len[1], &kept))
        return false;
    p->len[1] = kept;
    return true;
}

bool ff_vive_vorbis_setup_state(uint64_t ctx, uint64_t *count, uint64_t *extra)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    *count = v->priv->count;
    *extra = !!v->stream->codecpar->extradata;
    return true;
}

bool ff_vive_vorbis_extra_size(uint64_t ctx, uint64_t chain, uint64_t *size)
{
    struct oggvorbis_private *p = ((VorbisInput *)(uintptr_t)ctx)->priv;
    if (chain)
        return vive_ogg_vorbis_extra_size(p->header_size, p->comment_size, p->setup_size, 1, size);
    return vive_ogg_vorbis_extra_size(p->len[0], p->len[1], p->len[2], 0, size);
}

bool ff_vive_vorbis_allocate(uint64_t capacity, uint64_t *data)
{
    *data = (uintptr_t)av_mallocz(capacity + AV_INPUT_BUFFER_PADDING_SIZE);
    return true;
}

bool ff_vive_vorbis_extra_write(uint64_t ctx, uint64_t chain, uint64_t raw, uint64_t capacity,
                                 uint64_t *used)
{
    struct oggvorbis_private *p = ((VorbisInput *)(uintptr_t)ctx)->priv;
    uint8_t *dst = (uint8_t *)(uintptr_t)raw;
    if (chain)
        return vive_ogg_vorbis_extra(dst, capacity, p->header, p->header_size, p->comment,
                                     p->comment_size, p->setup, p->setup_size, 1, used);
    return vive_ogg_vorbis_extra(dst, capacity, p->packet[0], p->len[0], p->packet[1], p->len[1],
                                 p->packet[2], p->len[2], 0, used);
}

bool ff_vive_vorbis_extra_install(uint64_t ctx, uint64_t chain, uint64_t raw, uint64_t used)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    if (chain) {
        av_freep(&v->ogg->new_extradata);
        v->ogg->new_extradata = (uint8_t *)(uintptr_t)raw;
        v->ogg->new_extradata_size = used;
    } else {
        av_freep(&v->stream->codecpar->extradata);
        v->stream->codecpar->extradata = (uint8_t *)(uintptr_t)raw;
        v->stream->codecpar->extradata_size = used;
    }
    return true;
}

bool ff_vive_vorbis_free(uint64_t raw)
{
    av_free((void *)(uintptr_t)raw);
    return true;
}

bool ff_vive_vorbis_modes(uint64_t ctx, uint64_t *valid)
{
    struct oggvorbis_private *p = ((VorbisInput *)(uintptr_t)ctx)->priv;
    *valid = vive_ogg_vorbis_modes(p->packet[0], p->len[0], p->packet[2], p->len[2], p->small,
                                   p->large, &p->count, &p->long_modes, &p->mode_mask, &p->prev_mask, &p->previous);
    return true;
}

static uint8_t **vorbis_chain_slot(struct oggvorbis_private *p, unsigned index, int **size)
{
    uint8_t **const slots[] = { &p->header, &p->comment, &p->setup };
    int *const sizes[] = { &p->header_size, &p->comment_size, &p->setup_size };
    *size = sizes[index];
    return slots[index];
}

bool ff_vive_vorbis_free_slot(uint64_t ctx, uint64_t index)
{
    struct oggvorbis_private *p = ((VorbisInput *)(uintptr_t)ctx)->priv;
    int *size;
    av_freep(index < 3 ? &p->packet[index] : vorbis_chain_slot(p, index - 3, &size));
    return true;
}

bool ff_vive_vorbis_clear_sizes(uint64_t ctx)
{
    struct oggvorbis_private *p = ((VorbisInput *)(uintptr_t)ctx)->priv;
    p->header_size = p->comment_size = p->setup_size = 0;
    return true;
}

bool ff_vive_vorbis_drop_extra(uint64_t ctx)
{
    AVCodecParameters *p = ((VorbisInput *)(uintptr_t)ctx)->stream->codecpar;
    av_freep(&p->extradata);
    p->extradata_size = 0;
    return true;
}

bool ff_vive_vorbis_replace_store(uint64_t ctx, uint64_t index, uint64_t *result)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    int *size;
    uint8_t **slot = vorbis_chain_slot(v->priv, index, &size);
    int ret = av_reallocp(slot, v->ogg->psize);
    if (ret >= 0) {
        memcpy(*slot, vorbis_data(v), v->ogg->psize);
        *size = v->ogg->psize;
    }
    *result = ret;
    return true;
}

bool ff_vive_vorbis_has_all(uint64_t ctx, uint64_t *ready)
{
    struct oggvorbis_private *p = ((VorbisInput *)(uintptr_t)ctx)->priv;
    *ready = p->header && p->comment && p->setup;
    return true;
}

bool ff_vive_vorbis_corrupt(uint64_t ctx)
{
    ((VorbisInput *)(uintptr_t)ctx)->ogg->pflags |= AV_PKT_FLAG_CORRUPT;
    return true;
}

bool ff_vive_vorbis_install_anchor(uint64_t ctx, uint64_t pts, uint64_t start, uint64_t duration)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    v->ogg->lastpts = v->ogg->lastdts = pts;
    v->stream->start_time = start;
    v->stream->duration = duration;
    v->priv->final_pts = AV_NOPTS_VALUE;
    v->priv->previous = v->priv->small;
    return true;
}

bool ff_vive_vorbis_set_duration(uint64_t ctx, uint64_t duration)
{
    ((VorbisInput *)(uintptr_t)ctx)->ogg->pduration = duration;
    return true;
}

bool ff_vive_vorbis_anchor(uint64_t ctx, uint64_t *active, uint64_t *anchor, uint64_t *corrupt,
                           uint64_t *comments, uint64_t *carry, uint64_t *origin, uint64_t *length)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    struct ogg_stream *os = v->ogg;
    struct oggvorbis_private *p = v->priv;
    return vive_ogg_vorbis_anchor(vorbis_data(v), os->bufpos - os->pstart, os->psize,
                                  os->segments + os->segp, os->nsegs - os->segp, os->granule,
                                  os->lastpts, !!(os->flags & OGG_FLAG_EOS), p->count, p->long_modes,
                                  p->mode_mask, p->prev_mask, p->small, p->large, v->stream->start_time,
                                  v->stream->duration, p->suffix, sizeof(p->suffix), os->serial,
                                  os->page_pos, os->segp, os->pstart, active, anchor, corrupt, comments,
                                  carry, origin, length);
}

bool ff_vive_vorbis_frame(uint64_t ctx, uint64_t carry, uint64_t *duration, uint64_t *flags)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    struct oggvorbis_private *p = v->priv;
    return vive_ogg_vorbis_frame(*vorbis_data(v), p->count, p->long_modes, p->mode_mask, p->prev_mask,
                                 p->small, p->large, p->previous, carry, duration, &p->previous, flags);
}

bool ff_vive_vorbis_final(uint64_t ctx)
{
    VorbisInput *v = (void *)(uintptr_t)ctx;
    struct ogg_stream *os = v->ogg;
    struct oggvorbis_private *p = v->priv;
    uint64_t final, sum, duration, trim;
    if (!vive_ogg_vorbis_final(1, os->lastpts, os->segp == os->nsegs, os->granule, p->final_pts,
                               p->final_duration, os->pduration, os->end_trimming,
                               &final, &sum, &duration, &trim))
        return false;
    p->final_pts = final;
    p->final_duration = (int64_t)sum;
    os->pduration = duration;
    os->end_trimming = trim;
    return true;
}

static void vorbis_cleanup(AVFormatContext *s, int idx)
{
    VorbisInput v = vorbis_input(s, idx);
    vive_ogg_vorbis_cleanup_cb((uintptr_t)&v, !!v.priv);
}

static int vorbis_header(AVFormatContext *s, int idx)
{
    VorbisInput v = vorbis_input(s, idx);
    uint64_t status;
    return vive_ogg_vorbis_header_cb((uintptr_t)&v, v.ogg->psize, AVERROR(ENOMEM), AVERROR_INVALIDDATA,
                                     AVERROR_PATCHWELCOME, AVERROR_UNKNOWN, &status)
           ? (int64_t)status : AVERROR_INVALIDDATA;
}

static int vorbis_packet(AVFormatContext *s, int idx)
{
    VorbisInput v = vorbis_input(s, idx);
    uint64_t status;
    return vive_ogg_vorbis_packet_cb((uintptr_t)&v, v.ogg->psize, !!(v.ogg->flags & OGG_FLAG_EOS),
                                     v.priv->count, AVERROR(ENOMEM), AVERROR_INVALIDDATA,
                                     AVERROR_PATCHWELCOME, &status) ? (int64_t)status : AVERROR_INVALIDDATA;
}
