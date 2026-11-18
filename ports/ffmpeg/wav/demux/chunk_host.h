/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

static int64_t next_tag(AVIOContext *pb, uint32_t *tag, int big_endian)
{
    uint64_t name, size;
    av_assert0(vive_wav_demux_next((uintptr_t)pb, big_endian, &name, &size));
    *tag = name;
    return size;
}

static int64_t wav_seek_tag(WAVDemuxContext *wav, AVIOContext *pb, int64_t offset, int whence)
{
    uint64_t at;
    av_assert0(vive_wav_demux_align(offset, wav->unaligned, &at));
    return avio_seek(pb, at, whence);
}
