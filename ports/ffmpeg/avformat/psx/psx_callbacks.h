/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PSX_CALLBACKS_H
#define VIVE_PSX_CALLBACKS_H

#include <vive_psx.h>
#include "libavformat/avformat.h"

typedef struct PsxInput {
    AVFormatContext *format;
    AVStream *stream;
    AVPacket *packet;
    int error;
} PsxInput;

static inline PsxInput *psx_input(uint64_t ref)
{
    return (PsxInput *)(uintptr_t)ref;
}

int ff_psx_header(AVFormatContext *, PsxHeader *);
int ff_psx_packet(AVFormatContext *, AVPacket *, PsxPacket *);

#define FF_PSX_DEMUXER(name, packet_root)                               \
static int name##_probe(const AVProbeData *p)                            \
{                                                                       \
    uint64_t score;                                                     \
    return vive_##name##_probe(p->buf, p->buf_size, &score) ? score : 0; \
}                                                                       \
static int name##_read_header(AVFormatContext *s)                        \
{                                                                       \
    return ff_psx_header(s, vive_##name##_header);                       \
}                                                                       \
static int name##_read_packet(AVFormatContext *s, AVPacket *p)           \
{                                                                       \
    return ff_psx_packet(s, p, vive_##packet_root);                      \
}

#endif
