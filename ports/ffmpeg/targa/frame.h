/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef TARGA_FRAME_H
#define TARGA_FRAME_H
#include "targa_vive.h"
#include "libavutil/imgutils.h"
#include "tga_decoder_planes.h"

typedef struct {
    AVCodecContext *ctx;
    AVPacket *pkt;
    AVFrame *frame;
    int *got;
    size_t available;
} TgaFrame;

static inline bool tga_result(int result, uint64_t *err)
{
    if (result >= 0)
        return true;
    *err = (int64_t)result;
    return false;
}

static inline bool tga_get(TgaFrame *job, uint64_t *err)
{
    return tga_result(ff_get_buffer(job->ctx, job->frame, 0), err);
}

static inline bool tga_publish(TgaFrame *job)
{
    *job->got = 1;
    return true;
}

static inline bool tga_discard(TgaFrame *job)
{
    av_frame_unref(job->frame);
    return true;
}
#endif
