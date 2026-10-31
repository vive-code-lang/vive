/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ENCODER_PLANES_H
#define VIVE_FFMPEG_ENCODER_PLANES_H
#include <stdbool.h>

typedef bool (*FFViveEncoderPlane)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                   uint64_t, uint64_t, uint64_t, uint64_t);

static inline int ff_vive_bind_encoder_plane(const AVFrame *frame, unsigned plane, size_t row, int rows,
                                             const AVPacket *pkt, size_t span, FFViveEncoderPlane check)
{
    const uint64_t address = (uintptr_t)frame->data[plane];
    const uint64_t output = (uintptr_t)pkt->data;
    const int64_t pitch = frame->linesize[plane];
    int referenced = 0;
    for (int i = 0; i < AV_NUM_DATA_POINTERS + frame->nb_extended_buf; i++) {
        const AVBufferRef *ref = i < AV_NUM_DATA_POINTERS ? frame->buf[i] : frame->extended_buf[i - AV_NUM_DATA_POINTERS];
        if (!ref)
            continue;
        referenced = 1;
        if (check(address, (uintptr_t)ref->data, ref->size, 0, pitch, row, rows, output, span))
            return 0;
    }
    if (!referenced && check(address, 0, 0, 1, pitch, row, rows, output, span))
        return 0;
    return AVERROR_INVALIDDATA;
}
#endif
