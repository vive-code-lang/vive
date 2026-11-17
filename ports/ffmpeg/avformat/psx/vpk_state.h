/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <psx_callbacks.h>

bool ff_vive_vpk_layout(uint64_t ref, uint64_t offset, uint64_t count, uint64_t tail)
{
    VPKDemuxContext *vpk = psx_input(ref)->format->priv_data;
    vpk->data_start = offset;
    vpk->block_count = count;
    vpk->last_block_size = tail;
    return true;
}

bool ff_vive_vpk_state(uint64_t ref, uint64_t *offset, uint64_t *count,
                       uint64_t *tail, uint64_t *block)
{
    VPKDemuxContext *vpk = psx_input(ref)->format->priv_data;
    *offset = vpk->data_start;
    *count = vpk->block_count;
    *tail = vpk->last_block_size;
    *block = vpk->current_block;
    return true;
}

bool ff_vive_vpk_block(uint64_t ref, uint64_t block)
{
    VPKDemuxContext *vpk = psx_input(ref)->format->priv_data;
    vpk->current_block = block;
    return true;
}

static int vpk_read_seek(AVFormatContext *s, int stream, int64_t timestamp, int flags)
{
    PsxInput input = { .format = s, .stream = s->streams[stream] };
    uint64_t result;
    return vive_vpk_seek((uintptr_t)&input, timestamp, &result) ? (int)(int64_t)result : AVERROR_BUG;
}
