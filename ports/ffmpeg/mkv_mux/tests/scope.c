/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <pthread.h>
#include "../adapter.c"

static void rejects(uint64_t ticket)
{
    uint64_t result = 0xf00d;
    assert(!vive_mkv_drain(ticket, 0, 0, &result));
    assert(!vive_mkv_finish(ticket, &result));
    assert(result == 0xf00d);
}

static void *other_thread(void *ticket)
{
    rejects(*(const uint64_t *)ticket);
    return NULL;
}

static void empty_packet(unsigned track, bool emitted)
{
    struct Sink sink = {0};
    AVFormatContext out = {.opaque = &sink};
    AVPacket packet = {.pts = 42, .dts = 42, .duration = 10, .stream_index = track};
    uint8_t *bytes;
    assert(avio_open_dyn_buf(&sink.io) == 0);
    assert(vive_mkv_sink_packet(&out, &packet) == 0);
    assert(vive_mkv_sink_trailer(&out) == 0 && sink.finished);
    int count = avio_close_dyn_buf(sink.io, &bytes);
    assert(count >= 0 && (count > 0) == emitted && sink.end == (emitted ? 52 : 0));
    av_free(bytes);
}

int main(void)
{
    struct Sink a = {0}, b = {0};
    uint64_t first, second, terminal, handle, done = 99;
    assert(issue_ticket(&first) && issue_ticket(&second) && issue_ticket(&terminal));
    assert(first != second && second != terminal);
    rejects(0);
    rejects(1);
    rejects(first);
    current = (struct Scope){&a, first};
    rejects((uintptr_t)&a);
    pthread_t thread;
    assert(!pthread_create(&thread, NULL, other_thread, &first));
    assert(!pthread_join(thread, NULL));
    assert(vive_mkv_drain(first, 0, 0, &done) && done == 0 && !a.claimed);
    rejects(first);

    current = (struct Scope){&b, second};
    rejects(first);
    assert(vive_mkv_io_claim(second, &handle) && handle == (uintptr_t)&b);
    rejects(second);
    assert(!vive_mkv_io_release((uintptr_t)&a, 1));
    assert(vive_mkv_io_release(handle, 1) && b.finished);
    current = (struct Scope){&b, terminal};
    rejects(terminal);

    empty_packet(1, false);
    empty_packet(0, true);

    atomic_store(&last_ticket, UINT64_MAX-1);
    assert(issue_ticket(&terminal) && terminal == UINT64_MAX);
    assert(!issue_ticket(&handle));
    return 0;
}
