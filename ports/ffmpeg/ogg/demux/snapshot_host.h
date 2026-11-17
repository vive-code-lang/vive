/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_snapshot_take(uint64_t context, uint64_t *address,
                               uint64_t *tracks, uint64_t *position)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    struct ogg_state *saved = ogg->state;
    *address = (uintptr_t)saved;
    *tracks = saved ? saved->nstreams : 0;
    *position = saved ? saved->pos : 0;
    if (saved)
        ogg->state = saved->next;
    return true;
}

bool ff_vive_ogg_snapshot_clear(uint64_t context, uint64_t address, uint64_t track)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    const struct ogg_state *saved = (struct ogg_state *)(uintptr_t)address;
    struct ogg_stream *stream = &ogg->streams[track];
    uint64_t discard;
    if (!vive_ogg_snapshot_discard((uintptr_t)saved->streams[track].private, &discard))
        return false;
    av_freep(&stream->buf);
    av_freep(&stream->new_metadata);
    av_freep(&stream->new_extradata);
    if (discard)
        free_stream(s, track);
    return true;
}

bool ff_vive_ogg_snapshot_install(uint64_t context, uint64_t address, uint64_t position)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    struct ogg_state *saved = (struct ogg_state *)(uintptr_t)address;
    avio_seek(s->pb, (int64_t)position, SEEK_SET);
    ogg->page_pos = -1;
    ogg->curidx = saved->curidx;
    memcpy(ogg->streams, saved->streams, saved->nstreams * sizeof(*ogg->streams));
    av_free(saved);
    return true;
}
