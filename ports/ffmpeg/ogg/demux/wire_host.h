/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/bswap.h"

typedef struct OggWire {
    AVIOContext *input;
    uint8_t *segments;
    uint64_t version, flags, granule, serial;
} OggWire;

static AVIOContext *wire_input(uint64_t context)
{
    return ((OggWire *)(uintptr_t)context)->input;
}

bool ff_vive_ogg_wire_checksum(uint64_t context, uint64_t sum)
{
    ffio_init_checksum(wire_input(context), ff_crc04C11DB7_update, av_bswap32(sum));
    return true;
}

bool ff_vive_ogg_wire_reserve(uint64_t context, uint64_t amount, uint64_t *code)
{
    *code = ffio_ensure_seekback(wire_input(context), amount);
    return true;
}

bool ff_vive_ogg_wire_position(uint64_t context, uint64_t *at)
{
    *at = avio_tell(wire_input(context));
    return true;
}

bool ff_vive_ogg_wire_fixed(uint64_t context)
{
    OggWire *job = (OggWire *)(uintptr_t)context;
    AVIOContext *pb = job->input;
    uint8_t scratch[18];
    const uint8_t *header = scratch;
    uint64_t sequence;
    if (pb->buf_end - pb->buf_ptr >= (int)sizeof(scratch))
        ffio_read_indirect(pb, scratch, sizeof(scratch), &header);
    else
        for (size_t i = 0; i < sizeof(scratch); ++i)
            scratch[i] = avio_r8(pb);
    return vive_ogg_page_fields(header, sizeof(scratch), &job->version, &job->flags,
                                &job->granule, &job->serial, &sequence);
}

bool ff_vive_ogg_wire_finish(uint64_t context, uint64_t *sum)
{
    *sum = av_bswap32(ffio_get_checksum(wire_input(context)));
    return true;
}

bool ff_vive_ogg_wire_stored(uint64_t context, uint64_t *value)
{
    *value = avio_rb32(wire_input(context));
    return true;
}

bool ff_vive_ogg_wire_count(uint64_t context, uint64_t *count)
{
    *count = avio_r8(wire_input(context));
    return true;
}

bool ff_vive_ogg_wire_segments(uint64_t context, uint64_t size, uint64_t *got)
{
    OggWire *job = (OggWire *)(uintptr_t)context;
    *got = avio_read(job->input, job->segments, size);
    return true;
}
