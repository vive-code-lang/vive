/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <psx_callbacks.h>
#include <vive_game_banks.h>

static int redspark_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_redspark_probe(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE, &score) ? score : 0;
}

static bool redspark_open(uint64_t job)
{
    uint8_t header[4096] = { 0 };
    return vive_redspark_header(job, header, sizeof(header));
}

static int redspark_read_header(AVFormatContext *s)
{
    return ff_psx_header(s, redspark_open);
}

static int redspark_read_packet(AVFormatContext *s, AVPacket *p)
{
    return ff_psx_packet(s, p, vive_redspark_packet);
}
