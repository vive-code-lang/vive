/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"
static AVIOContext *riff_input(uint64_t io) { return (AVIOContext *)(uintptr_t)io; }

bool ff_vive_rifi_position(uint64_t io, uint64_t *offset)
{
    *offset = avio_tell(riff_input(io));
    return true;
}

bool ff_vive_rifi_u32(uint64_t io, uint64_t *value)
{
    *value = avio_rl32(riff_input(io));
    return true;
}

bool ff_vive_rifi_end(uint64_t io, uint64_t *eof)
{
    *eof = !!avio_feof(riff_input(io));
    return true;
}

bool ff_vive_rifi_exhausted(uint64_t io, uint64_t *eof)
{
    *eof = !!riff_input(io)->eof_reached;
    return true;
}

bool ff_vive_rifi_seek_relative(uint64_t io, uint64_t distance)
{
    avio_seek(riff_input(io), (int64_t)distance, SEEK_CUR);
    return true;
}

bool ff_vive_rifi_skip(uint64_t io, uint64_t bytes)
{
    avio_skip(riff_input(io), (int64_t)bytes);
    return true;
}

bool ff_vive_rifi_log(uint64_t format, uint64_t reason)
{
    static const char *const messages[] = {"INFO subchunk truncated", "too big INFO subchunk",
        "truncated file", "out of memory, unable to read INFO tag", "premature end of file while reading INFO tag"};
    av_log((AVFormatContext *)(uintptr_t)format, reason == 3 ? AV_LOG_ERROR : AV_LOG_WARNING,
           "%s\n", messages[reason]);
    return true;
}

bool ff_vive_rifi_alloc(uint64_t size, uint64_t *pointer)
{
    *pointer = (uintptr_t)av_mallocz(size);
    return true;
}

bool ff_vive_rifi_read(uint64_t io, uint64_t ptr, uint64_t bytes, uint64_t *actual)
{
    *actual = avio_read(riff_input(io), (uint8_t *)(uintptr_t)ptr, (int)bytes);
    return true;
}

bool ff_vive_rifi_set(uint64_t format, uint64_t code, uint64_t ptr)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)format;
    char key[5];
    AV_WL32(key, code);
    key[4] = 0;
    av_dict_set(&s->metadata, key, (char *)(uintptr_t)ptr, AV_DICT_DONT_STRDUP_VAL);
    return true;
}

int ff_read_riff_info(AVFormatContext *s, int64_t size)
{
    uint64_t status;
    return vive_riff_info_read((uintptr_t)s, (uintptr_t)s->pb, size, AVERROR_EOF, AVERROR_INVALIDDATA,
                               AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}
