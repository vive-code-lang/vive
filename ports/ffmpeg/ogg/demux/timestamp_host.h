/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_timestamp_move(uint64_t context, uint64_t cell, uint64_t *landed)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    *landed = avio_seek(s->pb, *(int64_t *)(uintptr_t)cell, SEEK_SET);
    return true;
}

bool ff_vive_ogg_timestamp_reset(uint64_t context)
{
    ogg_reset((AVFormatContext *)(uintptr_t)context);
    return true;
}

bool ff_vive_ogg_timestamp_tell(uint64_t context, uint64_t *cursor)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    *cursor = avio_tell(s->pb);
    return true;
}

bool ff_vive_ogg_timestamp_packet(uint64_t context, uint64_t cell, uint64_t *code,
                                  uint64_t *stream, uint64_t *start, uint64_t *size)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    int64_t *pos = (int64_t *)(uintptr_t)cell;
    int i = -1, pstart = 0, psize = 0;
    *code = ogg_packet(s, &i, &pstart, &psize, pos);
    *stream = i;
    *start = pstart;
    *size = psize;
    return true;
}

bool ff_vive_ogg_timestamp_page(uint64_t context, uint64_t stream, uint64_t *flags, uint64_t *ogm)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    const struct ogg *ogg = s->priv_data;
    const struct ogg_stream *os = &ogg->streams[stream];
    *flags = os->flags;
    *ogm = os->codec == &ff_ogm_video_codec;
    return true;
}

bool ff_vive_ogg_timestamp_clock(uint64_t context, uint64_t stream, uint64_t start, uint64_t size,
                                 uint64_t cell, uint64_t *stamp, uint64_t *key, uint64_t *key_only, uint64_t *offset)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[stream];
    *stamp = ogg_calc_pts(s, stream, NULL);
    ogg_validate_keyframe(s, stream, start, size);
    *key = os->pflags & AV_PKT_FLAG_KEY;
    *key_only = os->keyframe_seek;
    *offset = *(int64_t *)(uintptr_t)cell;
    return true;
}

bool ff_vive_ogg_timestamp_store(uint64_t cell, uint64_t offset)
{
    *(int64_t *)(uintptr_t)cell = offset;
    return true;
}
