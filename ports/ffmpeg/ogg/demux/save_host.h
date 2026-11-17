/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_save_state(uint64_t context, uint64_t *address, uint64_t *tracks)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    struct ogg_state *saved = av_malloc(sizeof(*saved) + (ogg->nstreams - 1) * sizeof(*ogg->streams));
    *address = (uintptr_t)saved;
    *tracks = ogg->nstreams;
    if (saved) {
        saved->pos = avio_tell(s->pb);
        saved->curidx = ogg->curidx;
        saved->next = ogg->state;
        saved->nstreams = ogg->nstreams;
        memcpy(saved->streams, ogg->streams, ogg->nstreams * sizeof(*ogg->streams));
    }
    return true;
}

bool ff_vive_ogg_save_window(uint64_t address, uint64_t track, uint64_t *raw, uint64_t *why)
{
    const struct ogg_state *saved = (const struct ogg_state *)(uintptr_t)address;
    const struct ogg_stream *stream = &saved->streams[track];
    size_t size = (size_t)stream->bufsize + AV_INPUT_BUFFER_PADDING_SIZE;
    uint8_t *buf = av_mallocz(size);
    *why = buf ? 0 : AVERROR(ENOMEM);
    if (buf && !vive_ogg_snapshot_copy(stream->buf, stream->bufsize, buf, size, stream->bufpos)) {
        av_freep(&buf);
        *why = AVERROR_INVALIDDATA;
    }
    *raw = (uintptr_t)buf;
    return true;
}

bool ff_vive_ogg_save_install(uint64_t context, uint64_t track, uint64_t raw)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *stream = &ogg->streams[track];
    stream->buf = (uint8_t *)(uintptr_t)raw;
    stream->new_metadata = NULL;
    stream->new_metadata_size = 0;
    stream->new_extradata = NULL;
    stream->new_extradata_size = 0;
    return true;
}

bool ff_vive_ogg_save_attach(uint64_t context, uint64_t address)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    ogg->state = (struct ogg_state *)(uintptr_t)address;
    return true;
}

bool ff_vive_ogg_save_rollback(uint64_t context)
{
    ogg_restore((AVFormatContext *)(uintptr_t)context);
    return true;
}
