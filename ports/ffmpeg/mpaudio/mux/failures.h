/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Test fault boundaries at the muxer's real allocator, raw writer and ID3 callbacks. */
#include <stdlib.h>

static int mux_test_fault(const char *name)
{
    static int used;
    const char *fault = getenv("VIVE_MPA_MUX_FAULT");
    if (used || !fault || strcmp(fault, name))
        return 0;
    used = 1;
    return 1;
}

static int mux_queue_put(PacketList *list, AVPacket *packet,
                         int (*copy)(AVPacket *, const AVPacket *), int flags)
{
    return mux_test_fault("queue") ? AVERROR(ENOMEM) : avpriv_packet_list_put(list, packet, copy, flags);
}

static int mux_raw_write(AVFormatContext *s, AVPacket *packet)
{
    return mux_test_fault("write") ? AVERROR(EIO) : ff_raw_write_packet(s, packet);
}

static int mux_metadata(AVFormatContext *s, ID3v2EncContext *id3)
{
    return mux_test_fault("metadata") ? AVERROR(EIO) : ff_id3v2_write_metadata(s, id3);
}

static int mux_apic(AVFormatContext *s, ID3v2EncContext *id3, AVPacket *packet)
{
    return mux_test_fault("apic") ? AVERROR(EIO) : ff_id3v2_write_apic(s, id3, packet);
}
#define avpriv_packet_list_put mux_queue_put
#define ff_raw_write_packet mux_raw_write
#define ff_id3v2_write_metadata mux_metadata
#define ff_id3v2_write_apic mux_apic
