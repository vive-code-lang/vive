/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_w64_prefix.h"

typedef struct {
    AVFormatContext *format;
    AVIOContext *pb;
    WAVDemuxContext *wav;
    uint8_t *guid;
    AVStream *stream;
} ViveW64Prefix;

bool ff_vive_w64_prefix_riff(uint64_t ctx, uint64_t *status)
{
    ViveW64Prefix *p = (ViveW64Prefix *)(uintptr_t)ctx;
    *status = (uint32_t)ffio_read_size(p->pb, p->guid, 16);
    return true;
}

bool ff_vive_w64_prefix_guid(uint64_t ctx, uint64_t *kind)
{
    ViveW64Prefix *p = (ViveW64Prefix *)(uintptr_t)ctx;
    return vive_w64_guid(p->guid, 16, kind);
}

bool ff_vive_w64_prefix_size(uint64_t ctx, uint64_t *fits)
{
    ViveW64Prefix *p = (ViveW64Prefix *)(uintptr_t)ctx;
    *fits = vive_w64_riff_size(avio_rl64(p->pb));
    return true;
}

bool ff_vive_w64_prefix_wave(uint64_t ctx)
{
    ViveW64Prefix *p = (ViveW64Prefix *)(uintptr_t)ctx;
    avio_read(p->pb, p->guid, 16);
    return true;
}

bool ff_vive_w64_prefix_missing(uint64_t ctx)
{
    ViveW64Prefix *p = (ViveW64Prefix *)(uintptr_t)ctx;
    av_log(p->format, AV_LOG_ERROR, "could not find wave guid\n");
    return true;
}

bool ff_vive_w64_prefix_mark(uint64_t ctx)
{
    ViveW64Prefix *p = (ViveW64Prefix *)(uintptr_t)ctx;
    p->wav->w64 = 1;
    return true;
}

bool ff_vive_w64_prefix_stream(uint64_t ctx, uint64_t *created)
{
    ViveW64Prefix *p = (ViveW64Prefix *)(uintptr_t)ctx;
    p->stream = avformat_new_stream(p->format, NULL);
    *created = p->stream != NULL;
    return true;
}

static int ff_vive_w64_prefix(AVFormatContext *s, AVIOContext *pb, WAVDemuxContext *wav,
                               uint8_t guid[16], AVStream **stream)
{
    ViveW64Prefix prefix = { s, pb, wav, guid };
    uint64_t status;
    if (!vive_w64_prefix_open((uintptr_t)&prefix, (uint32_t)AVERROR_INVALIDDATA,
                              (uint32_t)AVERROR(ENOMEM), &status))
        return AVERROR_INVALIDDATA;
    *stream = prefix.stream;
    return (int32_t)status;
}
