/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "sink.h"

typedef struct AVFrame AVFrame;
void av_frame_free(AVFrame **frame);

bool vnls_release(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}
