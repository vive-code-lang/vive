/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* A single FFmpeg image selects one registered callback on its first use. */
#include <stdio.h>
#include <stdlib.h>

extern const FFInputFormat stock_mp3_demuxer, ff_mp3_packet_prior;

static int history_probe(const AVProbeData *pd)
{
    static int (*probe)(const AVProbeData *);
    if (!probe) {
        int stock = getenv("VIVE_MP3_PROBE_STOCK") != NULL;
        probe = stock ? stock_mp3_demuxer.read_probe : mp3_read_probe;
        if (getenv("VIVE_MP3_TRACE"))
            fprintf(stderr, "mp3-history probe %s\n", stock ? "stock" : "checked");
    }
    return probe(pd);
}

static int history_packet(AVFormatContext *s, AVPacket *pkt)
{
    static int (*read_packet)(AVFormatContext *, AVPacket *);
    if (!read_packet) {
        int prior = getenv("VIVE_MP3_PACKET_PRIOR") != NULL;
        read_packet = prior ? ff_mp3_packet_prior.read_packet : mp3_read_packet;
        if (getenv("VIVE_MP3_TRACE"))
            fprintf(stderr, "mp3-history packet %s\n", prior ? "prior" : "checked");
    }
    return read_packet(s, pkt);
}
