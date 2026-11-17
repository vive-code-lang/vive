/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/audio_fifo.h"
#include "libavutil/error.h"
#include "libavutil/fifo.h"
#include "libavutil/mem.h"

enum Action { SHORT_WRITE, STOP, ERROR, GROW, BORROW_READ, BORROW_WRITE, RESET };
struct Call { AVFifo *queue; enum Action action; unsigned step; };

static int callback(void *opaque, void *plane, size_t *count)
{
    struct Call *c = opaque;
    size_t n = *count > 2 ? 2 : *count;
    printf("offer %u %zu %zu %zu\n", c->step, *count,
           av_fifo_can_read(c->queue), av_fifo_can_write(c->queue));
    if (c->action == BORROW_READ)
        assert(!av_fifo_write(c->queue, plane, n));
    else if (c->action == BORROW_WRITE)
        assert(!av_fifo_read(c->queue, plane, n));
    else if (c->action == RESET) {
        av_fifo_reset2(c->queue);
        n = 0;
    } else if (c->step && c->action == ERROR) {
        *count = 0;
        return AVERROR(EINTR);
    } else if (c->step && c->action == STOP) {
        n = 0;
    } else {
        memset(plane, 19 + c->step, n * av_fifo_elem_size(c->queue));
        if (!c->step && c->action == GROW)
            assert(!av_fifo_grow2(c->queue, 5));
    }
    *count = n;
    c->step++;
    return 0;
}

static void record(AVFifo *q)
{
    uint8_t samples[128];
    size_t n = av_fifo_can_read(q), bytes = n * av_fifo_elem_size(q);
    assert(bytes <= sizeof(samples) && !av_fifo_peek(q, samples, n, 0));
    printf("state %zu %zu ", n, av_fifo_can_write(q));
    fwrite(samples, 1, bytes, stdout);
    putchar('\n');
}

static void queues(void)
{
    uint8_t input[64];
    for (size_t i = 0; i < sizeof(input); i++) input[i] = 31 + i;
    for (enum Action action = SHORT_WRITE; action <= RESET; action++) {
        AVFifo *q = av_fifo_alloc2(12, 3, AV_FIFO_FLAG_AUTO_GROW);
        assert(q && av_fifo_elem_size(q) == 3);
        av_fifo_auto_grow_limit(q, 25);
        assert(!av_fifo_write(q, input, 7));
        av_fifo_drain2(q, 4);
        struct Call c = { q, action, 0 };
        size_t count = action == BORROW_READ || action == BORROW_WRITE || action == RESET ? 3 : 6;
        int rc = action == BORROW_READ ? av_fifo_peek_to_cb(q, callback, &c, &count, 0) :
                 action == RESET ? av_fifo_read_to_cb(q, callback, &c, &count) :
                 av_fifo_write_from_cb(q, callback, &c, &count);
        printf("result %d %zu\n", rc, count);
        record(q);
        av_fifo_freep2(&q);
        assert(!q);
    }
}

static void audio(void)
{
    uint8_t input[3][128] = {{0}}, output[3][128];
    void *in[] = { input[0], input[1], input[2] };
    void *out[] = { output[0], output[1], output[2] };
    for (int c = 0; c < 3; c++)
        for (int i = 0; i < 128; i++) input[c][i] = 17 * c + i;
    for (int planar = 0; planar <= 1; planar++) {
        AVAudioFifo *q = av_audio_fifo_alloc(planar ? AV_SAMPLE_FMT_S16P : AV_SAMPLE_FMT_S16, 3, 3);
        assert(q);
        printf("empty %d\n", av_audio_fifo_peek_at(q, out, 0, 0));
        assert(av_audio_fifo_write(q, in, 3) == 3);
        av_max_alloc(24);
        int refusal = av_audio_fifo_write(q, in, 20);
        printf("refusal %d %d\n", refusal, av_audio_fifo_size(q));
        av_max_alloc(INT_MAX);
        assert(av_audio_fifo_write(q, in, 14) == 14);
        assert(!av_audio_fifo_realloc(q, 2));
        printf("shrink %d %d\n", av_audio_fifo_size(q), av_audio_fifo_space(q));
        memset(output, 29, sizeof(output));
        printf("peek %d\n", av_audio_fifo_peek_at(q, out, 3, 1));
        fwrite(output, 1, sizeof(output), stdout);
        assert(!av_audio_fifo_drain(q, 5));
        printf("read %d\n", av_audio_fifo_read(q, out, 19));
        fwrite(output, 1, sizeof(output), stdout);
        av_audio_fifo_reset(q);
        printf("reset %d %d\n", av_audio_fifo_size(q), av_audio_fifo_space(q));
        av_audio_fifo_free(q);
    }
}

int main(void)
{
    queues();
    audio();
    return ferror(stdout);
}
