/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/mem.h"
#include "qtrle_encode_history_host.h"

static AVFrame *picture(uint8_t color)
{
    AVFrame *frame = av_frame_alloc();
    assert(frame);
    frame->format = AV_PIX_FMT_RGB24;
    frame->width = 16;
    frame->height = 3;
    assert(av_frame_get_buffer(frame, 32) == 0);
    for (int y = 0; y < frame->height; ++y)
        memset(frame->data[0] + y * frame->linesize[0], color, 48);
    return frame;
}

int main(void)
{
    QtreHistorySlot history = {0};
    uint64_t slot = (uintptr_t)&history, status = UINT64_MAX, shells = 991;
    AVFrame *first = picture(0x54), *second = picture(0xab), *native = av_frame_clone(first);
    assert(native);
    av_max_alloc(1);
    assert(!vive_qtrle_history_new(slot, &shells) && shells == 991 && !history.previous && !history.spare);
    av_max_alloc(INT_MAX);
    assert(vive_qtrle_history_new(slot, &shells) && shells == 2);
    AVFrame *p = history.previous, *e = history.spare;
    assert(p && e && p != e && !vive_qtrle_history_new(slot, &shells) && history.previous == p && history.spare == e);
    assert(vive_qtrle_history_update(slot, (uintptr_t)first, &status) && !status);
    assert(history.previous == e && history.spare == p && !p->buf[0] && e->data[0] == first->data[0]);
    assert(av_buffer_get_ref_count(first->buf[0]) == 3);

    av_max_alloc(1);
    int stock_error = av_frame_replace(native, second);
    assert(vive_qtrle_history_update(slot, (uintptr_t)second, &status));
    int checked_error = -(int)status;
    bool stock_preserved = native->data[0] == first->data[0];
    bool checked_preserved = history.previous == e && e->data[0] == first->data[0] && e->data[0][0] == 0x54;
    assert(stock_error == AVERROR(ENOMEM) && checked_error == stock_error && !stock_preserved && checked_preserved);
    assert(history.spare == p && !p->buf[0]);
    assert(av_buffer_get_ref_count(first->buf[0]) == 2 && av_buffer_get_ref_count(second->buf[0]) == 1);

    av_max_alloc(INT_MAX);
    assert(vive_qtrle_history_update(slot, (uintptr_t)second, &status) && !status);
    bool alternate = history.previous == p && history.spare == e && !e->buf[0];
    bool retried = p->data[0] == second->data[0] && p->data[0][0] == 0xab;
    assert(alternate && retried);
    assert(av_buffer_get_ref_count(first->buf[0]) == 1 && av_buffer_get_ref_count(second->buf[0]) == 2);
    assert(vive_qtrle_history_close(slot, &shells) && shells == 0 && !history.previous && !history.spare);
    bool released = av_buffer_get_ref_count(second->buf[0]) == 1;
    assert(released);
    shells = status = 777;
    assert(!vive_qtrle_history_close(slot, &shells) && shells == 777);
    assert(!vive_qtrle_history_update(slot, (uintptr_t)second, &status) && status == 777);
    av_frame_free(&first);
    av_frame_free(&second);
    av_frame_free(&native);
    printf("{\"stock_ref_failure\":%d,\"checked_ref_failure\":%d,\"stock_previous_preserved\":%s,"
           "\"checked_previous_preserved\":%s,\"shells_alternate\":%s,\"retry_works\":%s,"
           "\"all_real_buffer_refs_released\":%s}\n", stock_error, checked_error,
           stock_preserved ? "true" : "false", checked_preserved ? "true" : "false",
           alternate ? "true" : "false", retried ? "true" : "false", released ? "true" : "false");
    return 0;
}
