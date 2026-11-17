/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_length_size(uint64_t context, uint64_t *bytes)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    *bytes = avio_size(s->pb);
    return true;
}

bool ff_vive_ogg_length_save(uint64_t context, uint64_t *result)
{
    *result = ogg_save((AVFormatContext *)(uintptr_t)context);
    return true;
}

bool ff_vive_ogg_length_restore(uint64_t context)
{
    ogg_restore((AVFormatContext *)(uintptr_t)context);
    return true;
}

bool ff_vive_ogg_length_tail(uint64_t context, uint64_t position)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    avio_seek(s->pb, (int64_t)position, SEEK_SET);
    ogg->page_pos = -1;
    return true;
}

bool ff_vive_ogg_length_read_page(uint64_t context, uint64_t *code, uint64_t *stream)
{
    int index = -1;
    *code = ogg_read_page((AVFormatContext *)(uintptr_t)context, &index, 1);
    *stream = index;
    return true;
}

bool ff_vive_ogg_length_track(uint64_t context, uint64_t stream, uint64_t *granule, uint64_t *known)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    *granule = ogg->streams[stream].granule;
    *known = !!ogg->streams[stream].codec;
    return true;
}

bool ff_vive_ogg_length_convert(uint64_t context, uint64_t stream, uint64_t granule,
                                uint64_t *stamp, uint64_t *start, uint64_t *mark)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    *stamp = checked_ogg_gptopts(s, stream, granule, NULL);
    *start = s->streams[stream]->start_time;
    *mark = ogg->streams[stream].got_start;
    return true;
}

bool ff_vive_ogg_length_write(uint64_t context, uint64_t stream, uint64_t duration, uint64_t mark)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    s->streams[stream]->duration = (int64_t)duration;
    ogg->streams[stream].got_start = (int64_t)mark;
    return true;
}

bool ff_vive_ogg_length_rewind(uint64_t context)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    avio_seek(s->pb, ffformatcontext(s)->data_offset, SEEK_SET);
    ogg_reset(s);
    return true;
}

bool ff_vive_ogg_length_read_packet(uint64_t context, uint64_t *code, uint64_t *stream)
{
    int index = -1;
    *code = ogg_packet((AVFormatContext *)(uintptr_t)context, &index, NULL, NULL, NULL);
    *stream = index;
    return true;
}

bool ff_vive_ogg_length_stamp(uint64_t context, uint64_t stream, uint64_t *pts,
                              uint64_t *duration, uint64_t *start, uint64_t *mark)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    *pts = ogg_calc_pts(s, stream, NULL);
    *duration = s->streams[stream]->duration;
    *start = s->streams[stream]->start_time;
    *mark = ogg->streams[stream].got_start;
    return true;
}
