/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_capture_begin(uint64_t context, uint64_t *got, uint64_t *window,
                               uint64_t *seekable, uint64_t *prior)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    uint8_t prefix[4] = { 0 };
    *got = avio_read(s->pb, prefix, sizeof(prefix));
    *window = AV_RL32(prefix);
    *seekable = s->pb->seekable & AVIO_SEEKABLE_NORMAL;
    *prior = ogg->page_pos;
    return true;
}

bool ff_vive_ogg_capture_seek(uint64_t context, uint64_t position)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    avio_seek(s->pb, position, SEEK_SET);
    ogg->page_pos = -1;
    return true;
}

bool ff_vive_ogg_capture_buffer(uint64_t context, uint64_t window, uint64_t scanned,
                                uint64_t *used, uint64_t *next)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    AVIOContext *pb = s->pb;
    *used = 0;
    *next = window;
    if (pb->buf_ptr == pb->buf_end || pb->eof_reached)
        return true;
    if (!vive_ogg_capture_chunk(window, pb->buf_ptr, pb->buf_end - pb->buf_ptr,
                                scanned, used, next))
        return false;
    pb->buf_ptr += *used;
    return true;
}

bool ff_vive_ogg_capture_octet(uint64_t context, uint64_t *octet, uint64_t *end)
{
    AVIOContext *pb = ((AVFormatContext *)(uintptr_t)context)->pb;
    *octet = avio_r8(pb);
    *end = avio_feof(pb);
    return true;
}

bool ff_vive_ogg_capture_missing(uint64_t context)
{
    av_log((AVFormatContext *)(uintptr_t)context, AV_LOG_INFO, "cannot find sync word\n");
    return true;
}
