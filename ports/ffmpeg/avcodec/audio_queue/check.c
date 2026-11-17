/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/audio_frame_queue.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>

static unsigned operations, refused, messages, rows;

static void log_event(void *ctx, int level, const char *format, va_list args)
{
    printf("log %d ", level);
    vprintf(format, args);
    ++messages;
}

static void snapshot(const AudioFrameQueue *q)
{
    printf("state %d %d %u %u", q->remaining_delay, q->remaining_samples,
           q->frame_count, q->frame_alloc);
    unsigned count = q->frame_count ? q->frame_count : !!q->frames;
    for (unsigned i = 0; i < count; ++i)
        printf(" %" PRId64 "/%d", q->frames[i].pts, q->frames[i].duration);
    putchar('\n');
    rows += count;
    ++operations;
}

static void add(AudioFrameQueue *q, int n, int64_t pts)
{
    AVFrame frame = { .pts = pts, .nb_samples = n };
    int rc = ff_af_queue_add(q, &frame);
    printf("add %d %" PRId64 " -> %d\n", n, pts, rc);
    refused += rc == AVERROR(ENOMEM);
    snapshot(q);
}

static void consume(AudioFrameQueue *q, int n, int outputs)
{
    int64_t pts = -922, duration = -711;
    ff_af_queue_remove(q, n, outputs & 1 ? &pts : NULL, outputs & 2 ? &duration : NULL);
    printf("remove %d %d -> %" PRId64 " %" PRId64 "\n", n, outputs, pts, duration);
    snapshot(q);
}

int main(void)
{
    static const AVRational clocks[] = {{1, 44100}, {1, 1000}, {1001, 30000}};
    static const int rates[] = {44100, 48000, 96000};
    static const int sizes[] = {0, 1, 128, 529, 1024, 1152, 2048};
    unsigned sessions = 0;
    av_log_set_callback(log_event);
    for (unsigned clock = 0; clock < 3; ++clock)
    for (unsigned rate = 0; rate < 3; ++rate)
    for (unsigned padding = 0; padding < 3; ++padding) {
        AVCodecContext s = { .sample_rate = rates[rate], .time_base = clocks[clock],
                             .initial_padding = sizes[padding + 2] * !!padding };
        AudioFrameQueue q = {0};
        ff_af_queue_init(&s, &q);
        consume(&q, 17, 3);
        av_max_alloc(1);
        add(&q, 128, 1);
        av_max_alloc(INT_MAX);
        add(&q, 1024, -1234);
        av_max_alloc(1);
        /* Use the spare allocation before the first refused growth. */
        for (int i = 0; i < 5; ++i)
            add(&q, 128, 20 + i);
        av_max_alloc(INT_MAX);
        consume(&q, q.remaining_samples + 23, 3);
        for (int i = 0; i < 70; ++i) {
            int n = sizes[(i * 3 + rate) % 7];
            int64_t pts = i % 5 ? (i - 24) * 11 - i % 4 * 25 : AV_NOPTS_VALUE;
            if (i % 7 < 4)
                add(&q, n, pts);
            else
                consume(&q, i % 11 == 0 ? q.remaining_samples + 17 : n, i % 4);
        }
        consume(&q, q.remaining_samples + 19, 3);
        consume(&q, 37, 3);
        if (padding)
            add(&q, 127, AV_NOPTS_VALUE);
        ff_af_queue_close(&q);
        snapshot(&q);
        ++sessions;
    }
    fprintf(stderr, "%u sessions, %u operations, %u retained rows, %u allocation refusals, %u log messages\n",
            sessions, operations, rows, refused, messages);
    return !refused;
}
