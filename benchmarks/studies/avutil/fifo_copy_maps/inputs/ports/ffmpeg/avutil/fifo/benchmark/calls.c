/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#include "libavutil/audio_fifo.h"
#include "libavutil/fifo.h"
#include "libavutil/frame.h"

enum { STREAM, FRAME, S16_97, S16_1024, FLTP_97, FLTP_1024 };
static AVFifo *queue;
static AVFrame frames[32];
static AVAudioFifo *audio;
static uint8_t src[2][4096], dst[2][4096];
static int samples, planes;

static void prepare(int op)
{
    if (op == STREAM || op == FRAME) {
        queue = av_fifo_alloc2(8, op == FRAME ? sizeof(AVFrame *) : sizeof(unsigned), 0);
        if (!queue) abort();
        for (unsigned i = 0; i < 4; i++) {
            AVFrame *frame = &frames[i];
            if (av_fifo_write(queue, op == FRAME ? (void *)&frame : (void *)&i, 1)) abort();
        }
    } else {
        samples = (op == S16_97 || op == FLTP_97) ? 97 : 1024;
        planes = op >= FLTP_97 ? 2 : 1;
        audio = av_audio_fifo_alloc(planes == 2 ? AV_SAMPLE_FMT_FLTP : AV_SAMPLE_FMT_S16,
                                    2, 2 * samples + 1);
        if (!audio) abort();
        for (size_t p = 0; p < 2; p++)
            for (size_t i = 0; i < sizeof(src[p]); i++)
                src[p][i] = i * 27 + i / 17 + p * 37;
    }
}

static uint64_t exchange(int op, size_t count)
{
    uint64_t sum = 0;
    if (op == STREAM) {
        for (size_t i = 0; i < count; i++) {
            unsigned in = (i + 4) % 32, out;
            if (av_fifo_write(queue, &in, 1) || av_fifo_read(queue, &out, 1)) abort();
            sum += out;
        }
    } else if (op == FRAME) {
        for (size_t i = 0; i < count; i++) {
            AVFrame *in = &frames[(i + 4) % 32], *out;
            if (av_fifo_write(queue, &in, 1) || av_fifo_read(queue, &out, 1)) abort();
            sum += out - frames;
        }
    } else {
        void *from[] = { src[0], src[1] }, *to[] = { dst[0], dst[1] };
        for (size_t i = 0; i < count; i++) {
            if (av_audio_fifo_write(audio, from, samples) != samples ||
                av_audio_fifo_read(audio, to, samples) != samples) abort();
            size_t offset = i % (4 * samples);
            sum += dst[0][offset];
            if (planes == 2) sum += dst[1][offset];
        }
    }
    return sum;
}

static uint64_t now(clockid_t clock)
{
    struct timespec t;
    if (clock_gettime(clock, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    int op = atoi(argv[1]);
    size_t iterations = strtoul(argv[2], NULL, 10);
    if (op < STREAM || op > FLTP_1024 || !iterations) return 2;
    prepare(op);
    uint64_t warm = exchange(op, 1024);
    struct rusage before, after;
    getrusage(RUSAGE_SELF, &before);
    int cpu0 = sched_getcpu();
    uint64_t utc0 = now(CLOCK_REALTIME), thread0 = now(CLOCK_THREAD_CPUTIME_ID);
    uint64_t start = now(CLOCK_MONOTONIC_RAW);
    uint64_t sum = exchange(op, iterations);
    uint64_t elapsed = now(CLOCK_MONOTONIC_RAW) - start;
    uint64_t thread = now(CLOCK_THREAD_CPUTIME_ID) - thread0, utc1 = now(CLOCK_REALTIME);
    int cpu1 = sched_getcpu();
    getrusage(RUSAGE_SELF, &after);
    if (audio) {
        for (int p = 0; p < planes; p++)
            if (memcmp(src[p], dst[p], 4 * samples)) abort();
        if (av_audio_fifo_size(audio)) abort();
        av_audio_fifo_free(audio);
    } else {
        if (av_fifo_can_read(queue) != 4) abort();
        av_fifo_freep2(&queue);
    }
    printf("%ld %d %d %zu %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %lu %lu %"PRIu64" %"PRIu64"\n",
           (long)getpid(), cpu0, cpu1, iterations, elapsed, thread, utc0, utc1,
           after.ru_nvcsw - before.ru_nvcsw, after.ru_nivcsw - before.ru_nivcsw, warm, sum);
}
