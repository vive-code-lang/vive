/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_close_window(uint64_t context, uint64_t index, uint64_t *slot)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    *slot = (uintptr_t)&ogg->streams[index].buf;
    return true;
}

bool ff_vive_ogg_close_codec(uint64_t context, uint64_t index)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    const struct ogg_codec *codec = ogg->streams[index].codec;
    if (codec && codec->cleanup)
        codec->cleanup(s, index);
    return true;
}

bool ff_vive_ogg_close_fields(uint64_t context, uint64_t index, uint64_t *private_slot,
                              uint64_t *metadata_slot, uint64_t *extradata_slot)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *stream = &ogg->streams[index];
    *private_slot = (uintptr_t)&stream->private;
    *metadata_slot = (uintptr_t)&stream->new_metadata;
    *extradata_slot = (uintptr_t)&stream->new_extradata;
    return true;
}

bool ff_vive_ogg_close_release(uint64_t address)
{
    av_freep((void *)(uintptr_t)address);
    return true;
}

bool ff_vive_ogg_close_count(uint64_t context, uint64_t *tracks)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    *tracks = ogg->nstreams;
    return true;
}

bool ff_vive_ogg_close_table(uint64_t context, uint64_t *slot)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    ogg->nstreams = 0;
    *slot = (uintptr_t)&ogg->streams;
    return true;
}
