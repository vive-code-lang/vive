/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_seek_reset(uint64_t context)
{
    ogg_reset((AVFormatContext *)(uintptr_t)context);
    return true;
}

bool ff_vive_ogg_seek_video(uint64_t context, uint64_t track, uint64_t *video)
{
    const AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    *video = s->streams[track]->codecpar->codec_type == AVMEDIA_TYPE_VIDEO;
    return true;
}

bool ff_vive_ogg_seek_key(uint64_t context, uint64_t track, uint64_t value)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    ogg->streams[track].keyframe_seek = value;
    return true;
}

bool ff_vive_ogg_seek_binary(uint64_t context, uint64_t track, uint64_t timestamp,
                             uint64_t flags, uint64_t *result)
{
    *result = ff_seek_frame_binary((AVFormatContext *)(uintptr_t)context, track, timestamp, flags);
    return true;
}
