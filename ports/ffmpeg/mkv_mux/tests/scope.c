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

static void index_storage(unsigned count, bool deny)
{
    AVFormatContext *out = avformat_alloc_context();
    assert(out);
    AVStream *v = avformat_new_stream(out, NULL);
    assert(v && avformat_new_stream(out, NULL));
    v->avg_frame_rate = (AVRational){25, 1};
    v->codecpar->width = v->codecpar->height = 16;
    assert(avio_open_dyn_buf(&out->pb) == 0 && (out->pb->seekable & AVIO_SEEKABLE_NORMAL));
    assert(vive_mkv_sink_open(out) == 0);
    struct Sink *s = out->opaque;
    for (unsigned i = 0; i < count; ++i) {
        AVPacket packet = {0};
        assert(av_new_packet(&packet, 1) == 0);
        *packet.data = (uint8_t)i;
        packet.pts = packet.dts = i * 10;
        packet.flags = AV_PKT_FLAG_KEY;
        assert(vive_mkv_sink_packet(out, &packet) == 0);
    }
    if (deny) av_max_alloc(1);
    int rc = vive_mkv_sink_trailer(out);
    if (deny) av_max_alloc(INT_MAX);
    assert(s->finished && !s->claimed && !s->streams[0].head && !out->pb->error);
    if (deny) {
        assert(rc == AVERROR(ENOMEM) && !s->first_cue && s->cluster_bytes > 16);
    } else if (count) {
        assert(rc == 0 && s->first_cue && s->first_cue->next && s->cues > s->cluster_start);
    } else {
        assert(rc == 0 && !s->first_cue && !s->cues);
    }
    uint8_t *bytes;
    assert(avio_close_dyn_buf(out->pb, &bytes) > 0);
    out->pb = NULL;
    av_free(bytes);
    vive_mkv_sink_close(out);
    avformat_free_context(out);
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
    index_storage(0, false);
    index_storage(350, false);
    index_storage(1, true);

    atomic_store(&last_ticket, UINT64_MAX-1);
    assert(issue_ticket(&terminal) && terminal == UINT64_MAX);
    assert(!issue_ticket(&handle));
    return 0;
}
