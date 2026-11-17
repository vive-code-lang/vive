/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/packet.h"
#include "libavutil/error.h"
#include "libavutil/frame.h"
#include "libavutil/mem.h"
#include "fftools/thread_queue.h"

struct Run { ThreadQueue *queue; int status; };
static int send_packet(ThreadQueue *q, unsigned stream, AVPacket *p, unsigned pts)
{
    if (av_new_packet(p, 1) < 0) return -1;
    p->data[0] = (uint8_t)pts;
    p->pts = pts;
    int rc = tq_send(q, stream, p);
    av_packet_unref(p);
    return rc;
}
static void *produce(void *opaque)
{
    struct Run *run = opaque;
    AVPacket *p = av_packet_alloc();
    run->status = p ? 0 : -1;
    for (unsigned i = 0; i < 512 && run->status == 0; ++i)
        run->status = send_packet(run->queue, i % 2, p, i);
    tq_send_finish(run->queue, 0);
    tq_send_finish(run->queue, 1);
    av_packet_free(&p);
    return NULL;
}
int main(void)
{
    AVPacket *p = av_packet_alloc();
    ThreadQueue *q = tq_alloc(2, 1, THREAD_QUEUE_PACKETS);
    if (!p || !q) return 1;
    struct Run run = {q, 0};
    pthread_t thread;
    tq_choke(q, 1);
    if (pthread_create(&thread, NULL, produce, &run)) return 2;
    tq_choke(q, 0);
    unsigned count = 0, ended = 0;
    for (;;) {
        int idx, rc = tq_receive(q, &idx, p);
        if (rc == AVERROR_EOF) {
            if (idx < 0) break;
            if (idx > 1 || (ended & (1u << idx))) return 3;
            ended |= 1u << idx;
            continue;
        }
        if (rc || idx != (int)count % 2 || p->pts != count || p->size != 1 || p->data[0] != (uint8_t)count) return 4;
        count++;
        av_packet_unref(p);
    }
    pthread_join(thread, NULL);
    if (count != 512 || ended != 3 || run.status) return 5;
    if (send_packet(q, 0, p, 0) != AVERROR(EINVAL)) return 6;
    tq_free(&q);
    if (q) return 7;
    q = tq_alloc(2, 3, THREAD_QUEUE_PACKETS);
    if (!q || send_packet(q, 0, p, 1) || send_packet(q, 1, p, 2)) return 8;
    tq_receive_finish(q, 0);
    int idx;
    if (tq_receive(q, &idx, p) || idx != 1 || p->pts != 2) return 9;
    av_packet_unref(p);
    if (send_packet(q, 0, p, 9) != AVERROR_EOF || send_packet(q, 0, p, 9) != AVERROR(EINVAL)) return 10;
    tq_send_finish(q, 1);
    if (tq_receive(q, &idx, p) != AVERROR_EOF || idx != 1) return 11;
    if (tq_receive(q, &idx, p) != AVERROR_EOF || idx != -1) return 12;
    tq_free(&q);
    av_packet_free(&p);
    AVFrame *frame = av_frame_alloc();
    q = tq_alloc(1, 1, THREAD_QUEUE_FRAMES);
    if (!frame || !q) return 13;
    frame->pts = 123;
    if (tq_send(q, 0, frame) || tq_receive(q, &idx, frame) || idx || frame->pts != 123) return 14;
    av_frame_unref(frame);
    tq_send_finish(q, 0);
    if (tq_receive(q, &idx, frame) != AVERROR_EOF || idx || tq_receive(q, &idx, frame) != AVERROR_EOF || idx != -1) return 15;
    tq_free(&q);
    av_frame_free(&frame);
    tq_free(&q);
    av_max_alloc(1);
    if (tq_alloc(1, 1, THREAD_QUEUE_PACKETS)) return 16;
    puts("512 packet transfers, cancellation, per-stream EOF, frames and allocation refusal");
    return 0;
}
