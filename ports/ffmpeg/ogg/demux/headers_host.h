/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_header_begin(uint64_t context)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    ogg->curidx = -1;
    return true;
}
bool ff_vive_ogg_header_packet(uint64_t context, uint64_t *result, uint64_t *complete)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    *result = ogg_packet(s, NULL, NULL, NULL, NULL);
    *complete = ogg->headers;
    return true;
}
bool ff_vive_ogg_header_found(uint64_t context, uint64_t *tracks)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    const struct ogg *ogg = s->priv_data;
    av_log(s, AV_LOG_TRACE, "found headers\n");
    *tracks = ogg->nstreams;
    return true;
}
bool ff_vive_ogg_header_fields(uint64_t context, uint64_t index, uint64_t *header, uint64_t *known,
                               uint64_t *expected, uint64_t *received, uint64_t *granule)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    const struct ogg *ogg = s->priv_data;
    const struct ogg_stream *os = &ogg->streams[index];
    *header = os->header;
    *known = !!os->codec;
    *expected = os->codec ? os->codec->nb_header : 0;
    *received = os->nb_header;
    *granule = os->start_granule;
    return true;
}
bool ff_vive_ogg_header_take(uint64_t context, uint64_t index, uint64_t *address)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[index];
    av_log(s, AV_LOG_ERROR, "Header parsing failed for stream %d\n", (int)index);
    os->codec = NULL;
    *address = (uintptr_t)os->private;
    os->private = NULL;
    return true;
}
bool ff_vive_ogg_header_free(uint64_t address)
{
    av_free((void *)(uintptr_t)address);
    return true;
}
bool ff_vive_ogg_header_warning(uint64_t context, uint64_t index, uint64_t *recognition)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    const struct ogg *ogg = s->priv_data;
    const struct ogg_stream *os = &ogg->streams[index];
    av_log(s, AV_LOG_WARNING, "Headers mismatch for stream %d: expected %d received %d.\n",
           (int)index, os->codec->nb_header, os->nb_header);
    *recognition = s->error_recognition;
    return true;
}
bool ff_vive_ogg_header_stamp(uint64_t context, uint64_t index, uint64_t granule)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    ogg->streams[index].lastpts = s->streams[index]->start_time = checked_ogg_gptopts(s, index, granule, NULL);
    return true;
}
bool ff_vive_ogg_header_length(uint64_t context, uint64_t *result)
{
    *result = ogg_get_length((AVFormatContext *)(uintptr_t)context);
    return true;
}
