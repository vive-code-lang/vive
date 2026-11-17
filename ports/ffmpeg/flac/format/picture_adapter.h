/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "picture_abi.h"

bool ff_vive_flac_picture_mime(uint64_t index, uint64_t *codec, uint64_t *length)
{
    const CodecMime *entry = &ff_id3v2_mime_tags[index];
    *codec = entry->id;
    *length = strlen(entry->str);
    return true;
}

bool ff_vive_flac_picture_put_mime(uint64_t sink, uint64_t index)
{
    const char *mime = ff_id3v2_mime_tags[index].str;
    avio_write((AVIOContext *)(uintptr_t)sink, (const uint8_t *)mime, strlen(mime));
    return true;
}

bool ff_vive_flac_picture_put_u32(uint64_t sink, uint64_t value)
{
    avio_wb32((AVIOContext *)(uintptr_t)sink, value);
    return true;
}

bool ff_vive_flac_picture_put_data(uint64_t sink, const uint8_t *data, size_t size)
{
    avio_write((AVIOContext *)(uintptr_t)sink, data, size);
    return true;
}

static int flac_write_picture(AVFormatContext *s, AVPacket *pkt)
{
    if (!pkt->data)
        return 0;
    FlacMuxerContext *c = s->priv_data;
    const AVStream *st = s->streams[pkt->stream_index];
    const AVCodecParameters *par = st->codecpar;
    const AVPixFmtDescriptor *pix = av_pix_fmt_desc_get(par->format);
    const AVDictionaryEntry *comment = av_dict_get(st->metadata, "comment", NULL, 0);
    const AVDictionaryEntry *title = av_dict_get(st->metadata, "title", NULL, 0);
    const char *tag = comment ? comment->value : "";
    const char *desc = title ? title->value : "";
    uint64_t next, type, block, status;
    if (!vive_flac_picture_write((const uint8_t *)tag, strlen(tag),
                                 (const uint8_t *)desc, strlen(desc), pkt->data, pkt->size,
                                 (uintptr_t)s->pb, par->codec_id, par->codec_id == AV_CODEC_ID_PNG,
                                 (unsigned)par->width, (unsigned)par->height,
                                 pix ? av_get_bits_per_pixel(pix) : 0, c->attached_types,
                                 &next, &type, &block, &status))
        return AVERROR_EXTERNAL;
    c->attached_types = next;
    switch (status) {
    case 0: return 0;
    case 1:
        av_log(s, AV_LOG_ERROR, "No mimetype is known for stream %d, cannot "
               "write an attached picture.\n", st->index);
        break;
    case 2:
        av_log(s, AV_LOG_ERROR, "Duplicate attachment for type '%s'\n", ff_id3v2_picture_types[type]);
        break;
    case 3:
        av_log(s, AV_LOG_ERROR, "File icon attachment must be a 32x32 PNG");
        break;
    case 4:
        av_log(s, AV_LOG_ERROR, "Picture block too big %d >= %d\n", (int)block, 1 << 24);
        break;
    }
    return AVERROR(EINVAL);
}
