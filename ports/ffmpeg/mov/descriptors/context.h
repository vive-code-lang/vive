/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MP4_DESCRIPTOR_CONTEXT_H
#define VIVE_FFMPEG_MP4_DESCRIPTOR_CONTEXT_H
#include "abi.h"
typedef struct Mp4DescriptorIO {
    void *log;
    AVIOContext *pb;
    AVStream *stream;
} Mp4DescriptorIO;
#endif
