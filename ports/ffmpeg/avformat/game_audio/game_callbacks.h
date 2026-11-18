/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_GAME_CALLBACKS_H
#define VIVE_GAME_CALLBACKS_H
#include <vive_game_audio.h>
#include <psx_callbacks.h>

#define FF_GAME_DEMUXER(name, packet_root)                                       \
static int name##_probe(const AVProbeData *p)                                     \
{                                                                                \
    uint64_t score;                                                              \
    size_t length = (size_t)p->buf_size + AVPROBE_PADDING_SIZE;                   \
    return vive_##name##_probe(p->buf, length, &score) ? score : 0;               \
}                                                                                \
static int name##_read_header(AVFormatContext *s)                                 \
{                                                                                \
    return ff_psx_header(s, vive_##name##_header);                                \
}                                                                                \
static int name##_read_packet(AVFormatContext *s, AVPacket *p)                    \
{                                                                                \
    return ff_psx_packet(s, p, vive_##packet_root);                               \
}
#endif
