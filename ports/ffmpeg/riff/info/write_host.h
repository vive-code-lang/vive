/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"
#include "order.h"
#include "libavutil/avassert.h"
#include "libavutil/intreadwrite.h"
static AVIOContext *riff_output(uint64_t io) { return (AVIOContext *)(uintptr_t)io; }
static AVFormatContext *riff_format(uint64_t s) { return (AVFormatContext *)(uintptr_t)s; }

bool ff_vive_rifo_tell(uint64_t io, uint64_t *offset) { *offset = avio_tell(riff_output(io)); return true; }
bool ff_vive_rifo_seek(uint64_t io, uint64_t pos) { avio_seek(riff_output(io), (int64_t)pos, SEEK_SET); return true; }
bool ff_vive_rifo_u32(uint64_t io, uint64_t v) { avio_wl32(riff_output(io), v); return true; }
bool ff_vive_rifo_u8(uint64_t io, uint64_t v) { avio_w8(riff_output(io), v); return true; }
bool ff_vive_rifo_even(uint64_t pos) { av_assert0((pos & 1) == 0); return true; }

bool ff_vive_rifo_fourcc(uint64_t key, uint64_t *tag)
{
    *tag = AV_RL32((const uint8_t *)(uintptr_t)key);
    return true;
}

bool ff_vive_rifo_length(uint64_t value, uint64_t *bytes)
{
    *bytes = strlen((const char *)(uintptr_t)value);
    return true;
}

bool ff_vive_rifo_put_string(uint64_t io, uint64_t value)
{
    avio_put_str(riff_output(io), (const char *)(uintptr_t)value);
    return true;
}

bool ff_vive_rifo_convert(uint64_t format)
{
    ff_metadata_conv(&riff_format(format)->metadata, ff_riff_info_conv, NULL);
    return true;
}

bool ff_vive_rifo_find(uint64_t format, uint64_t index, uint64_t *present, uint64_t *key, uint64_t *value)
{
    const AVDictionaryEntry *t = av_dict_get(riff_format(format)->metadata, riff_info_keys[index], NULL, AV_DICT_MATCH_CASE);
    *present = !!t;
    *key = t ? (uintptr_t)t->key : 0;
    *value = t ? (uintptr_t)t->value : 0;
    return true;
}

bool ff_vive_rifo_current_io(uint64_t format, uint64_t *io)
{
    *io = (uintptr_t)riff_format(format)->pb;
    return true;
}

int64_t ff_start_tag(AVIOContext *pb, const char *tag)
{
    uint64_t start;
    return vive_riff_chunk_begin((uintptr_t)pb, AV_RL32(tag), &start) ? (int64_t)start : AVERROR_INVALIDDATA;
}

void ff_end_tag(AVIOContext *pb, int64_t start)
{
    vive_riff_chunk_end((uintptr_t)pb, start);
}

void ff_riff_write_info_tag(AVIOContext *pb, const char *tag, const char *str)
{
    vive_riff_info_tag((uintptr_t)pb, (uintptr_t)tag, (uintptr_t)str);
}

void ff_riff_write_info(AVFormatContext *s)
{
    vive_riff_info_write((uintptr_t)s, (uintptr_t)s->pb, FF_ARRAY_ELEMS(riff_info_keys));
}
