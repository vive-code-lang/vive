/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_flac_private.h"

typedef struct MkvFlacPrivate {
    AVFormatContext *format;
    MatroskaTrack *track;
    int *offset;
} MkvFlacPrivate;

static MkvFlacPrivate *mkv_flac_host(uint64_t word) { return (MkvFlacPrivate *)(uintptr_t)word; }

bool ff_vive_mkv_flac_streaminfo(uint64_t host, uint64_t size, uint64_t offset)
{
    MkvFlacPrivate *f = mkv_flac_host(host);
    f->track->codec_priv.size = size;
    if (offset != UINT64_MAX)
        *f->offset = offset;
    return true;
}

bool ff_vive_mkv_flac_comments(uint64_t host, const uint8_t *data, size_t length, uint64_t *mask)
{
    AVDictionary *tags = NULL;
    ff_vorbis_comment(mkv_flac_host(host)->format, &tags, data, length, 0);
    const AVDictionaryEntry *item = av_dict_get(tags, "WAVEFORMATEXTENSIBLE_CHANNEL_MASK", NULL, 0);
    *mask = UINT64_MAX;
    bool parsed = !item || vive_mkv_flac_mask((const uint8_t *)item->value, strlen(item->value), mask);
    av_dict_free(&tags);
    return parsed;
}

bool ff_vive_mkv_flac_layout(uint64_t host, uint64_t mask)
{
    av_channel_layout_from_mask(&mkv_flac_host(host)->track->stream->codecpar->ch_layout, mask);
    return true;
}

bool ff_vive_mkv_flac_log(uint64_t host, uint64_t kind)
{
    av_log(mkv_flac_host(host)->format, AV_LOG_WARNING,
           kind ? "Invalid value of WAVEFORMATEXTENSIBLE_CHANNEL_MASK\n" : "Invalid FLAC private data\n");
    return true;
}
