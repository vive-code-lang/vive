/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_track_state(uint64_t context, uint64_t *count, uint64_t *saved)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    *count = ogg->nstreams;
    *saved = !!ogg->state;
    return true;
}

bool ff_vive_ogg_track_blocked(uint64_t context)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    av_log(s, AV_LOG_ERROR, "New streams are not supposed to be added "
           "in between Ogg context save/restore operations.\n");
    return true;
}

bool ff_vive_ogg_track_table(uint64_t context, uint64_t count, uint64_t *row)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *next = av_realloc_array(ogg->streams, count, sizeof(*next));
    *row = 0;
    if (next) {
        ogg->streams = next;
        struct ogg_stream *os = &next[count - 1];
        memset(os, 0, sizeof(*os));
        *row = (uintptr_t)os;
    }
    return true;
}

bool ff_vive_ogg_track_window(uint64_t row, uint64_t serial, uint64_t capacity,
                              uint64_t bytes, uint64_t header, uint64_t granule,
                              uint64_t *address)
{
    struct ogg_stream *os = (struct ogg_stream *)(uintptr_t)row;
    os->serial = serial;
    os->bufsize = capacity;
    os->buf = av_malloc(bytes);
    os->header = (int64_t)header;
    os->start_granule = granule;
    *address = (uintptr_t)os->buf;
    return true;
}

bool ff_vive_ogg_track_stream(uint64_t context, uint64_t *address)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    *address = (uintptr_t)avformat_new_stream(s, NULL);
    return true;
}

bool ff_vive_ogg_track_release(uint64_t row)
{
    struct ogg_stream *os = (struct ogg_stream *)(uintptr_t)row;
    av_freep(&os->buf);
    return true;
}

bool ff_vive_ogg_track_clock(uint64_t context, uint64_t stream, uint64_t id,
                             uint64_t bits, uint64_t num, uint64_t den, uint64_t *count)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    AVStream *st = (AVStream *)(uintptr_t)stream;
    st->id = id;
    avpriv_set_pts_info(st, bits, num, den);
    *count = ogg->nstreams;
    return true;
}

bool ff_vive_ogg_track_publish(uint64_t context, uint64_t count)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    ogg->nstreams = count;
    return true;
}
