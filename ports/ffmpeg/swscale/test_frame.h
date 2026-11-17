/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_TEST_FRAME_H
#define VIVE_SWS_TEST_FRAME_H
#include "libavutil/frame.h"
#include <stdlib.h>

/* The fixture owns the storage. Give libswscale the exact lifetime and extent
 * while retaining the original signed plane origins and pitches. */
static void sws_test_borrowed_buffer(void *opaque, uint8_t *data) {}

static AVFrame *sws_fixture_borrow_frame(enum AVPixelFormat format, int w, int h, uint8_t *const data[],
                              const int stride[], uint8_t *const allocation[], const size_t size[])
{
    AVFrame *frame = av_frame_alloc();
    if (!frame) abort();
    frame->format = format;
    frame->width = w;
    frame->height = h;
    for (int p = 0; p < 4; ++p) {
        if (!size[p]) continue;
        frame->buf[p] = av_buffer_create(allocation[p], size[p], sws_test_borrowed_buffer, NULL, 0);
        if (!frame->buf[p]) abort();
        frame->data[p] = data[p];
        frame->linesize[p] = stride[p];
    }
    return frame;
}
#endif
