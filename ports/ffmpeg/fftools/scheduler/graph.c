/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise scheduler errors, startup rollback and cancellation using its public C API. */
#include <assert.h>
#include <pthread.h>
#include <stdio.h>

#include "fftools/ffmpeg_sched.h"
#include "libavcodec/packet.h"
#include "libavutil/avutil.h"
#include "libavutil/log.h"

typedef struct Run {
    const AVClass *class;
    Scheduler *sch;
    pthread_mutex_t lock;
    pthread_cond_t first;
    int received;
    unsigned char bytes[20];
    unsigned used;
} Run;

static int idle(void *arg) { return 0; }
static int refuse(void *arg) { return AVERROR(EIO); }

static int feed(void *arg)
{
    Run *r = arg;
    AVPacket *pkt = av_packet_alloc();
    int code;
    for (int64_t ts = 0; ; ts++) {
        assert(av_new_packet(pkt, 1) == 0);
        pkt->stream_index = 0;
        pkt->dts = ts;
        pkt->duration = 1;
        pkt->time_base = (AVRational){ 1, 1000 };
        code = sch_demux_send(r->sch, 0, pkt, 0);
        if (code < 0) break;
    }
    av_packet_free(&pkt);
    return code;
}

static int drain(void *arg)
{
    Run *r = arg;
    AVPacket *pkt = av_packet_alloc();
    int code;
    while ((code = sch_mux_receive(r->sch, 0, pkt)) >= 0) {
        av_packet_unref(pkt);
        pthread_mutex_lock(&r->lock);
        r->received = 1;
        pthread_cond_signal(&r->first);
        pthread_mutex_unlock(&r->lock);
    }
    av_packet_free(&pkt);
    return code;
}

static int feed_buffer(void *arg)
{
    Run *r = arg;
    AVPacket *pkt = av_packet_alloc();
    int code = 0;
    for (int stream = 0; stream < 2; stream++) {
        for (int i = 0; i < 10; i++) {
            assert(av_new_packet(pkt, 1) == 0);
            pkt->data[0] = 2 * i + !stream;
            pkt->stream_index = stream;
            pkt->time_base = (AVRational){ 1, stream ? 500 : 1000 };
            pkt->dts = stream ? i : i == 0 ? AV_NOPTS_VALUE : 2 * i + 1;
            code = sch_demux_send(r->sch, 0, pkt, 0);
            if (code < 0) goto done;
        }
    }
    assert(av_new_packet(pkt, 1) == 0);
    pkt->stream_index = 0;
    assert(sch_demux_send(r->sch, 0, pkt, DEMUX_SEND_STREAMCOPY_EOF) == AVERROR_EOF);
    code = sch_mux_stream_ready(r->sch, 0, 0);
    if (code >= 0) code = sch_mux_stream_ready(r->sch, 0, 1);
done:
    av_packet_free(&pkt);
    return code;
}

static int drain_buffer(void *arg)
{
    Run *r = arg;
    AVPacket *pkt = av_packet_alloc();
    int code;
    for (;;) {
        code = sch_mux_receive(r->sch, 0, pkt);
        if (code < 0) {
            if (pkt->stream_index >= 0 && code == AVERROR_EOF) continue;
            break;
        }
        assert(r->used < sizeof(r->bytes));
        r->bytes[r->used++] = pkt->data[0];
        av_packet_unref(pkt);
    }
    av_packet_free(&pkt);
    return code;
}

static void delayed(Run *r, int limited)
{
    int64_t ts;
    r->sch = sch_alloc();
    assert(sch_add_demux(r->sch, feed_buffer, r) == 0);
    assert(sch_add_mux(r->sch, drain_buffer, idle, r, 0, 1) == 0);
    for (int i = 0; i < 2; i++) {
        assert(sch_add_demux_stream(r->sch, 0) == i);
        assert(sch_add_mux_stream(r->sch, 0) == i);
        sch_mux_stream_buffering(r->sch, 0, i, limited ? 0 : SIZE_MAX, 8);
        assert(sch_connect(r->sch, SCH_DSTREAM(0, i), SCH_MSTREAM(0, i)) == 0);
    }
    assert(sch_start(r->sch) == 0);
    while (!sch_wait(r->sch, 10000, &ts)) {}
    assert(sch_stop(r->sch, NULL) == (limited ? AVERROR_BUFFER_TOO_SMALL : 0));
    if (!limited) {
        assert(r->used == sizeof(r->bytes));
        for (unsigned i = 0; i < r->used; i++)
            assert(r->bytes[i] == (i < 2 ? 1 - i : i));
    }
    sch_free(&r->sch);
}

static void connected(Run *r, int (*init)(void *))
{
    assert(sch_add_demux(r->sch, feed, r) == 0);
    assert(sch_add_demux_stream(r->sch, 0) == 0);
    assert(sch_add_mux(r->sch, drain, init, r, 0, 1) == 0);
    assert(sch_add_mux_stream(r->sch, 0) == 0);
    assert(sch_connect(r->sch, SCH_DSTREAM(0, 0), SCH_MSTREAM(0, 0)) == 0);
    assert(sch_mux_stream_ready(r->sch, 0, 0) == 0);
}

int main(void)
{
    Run r = { .lock = PTHREAD_MUTEX_INITIALIZER, .first = PTHREAD_COND_INITIALIZER };
    int64_t ts = 17;
    r.sch = sch_alloc();
    assert(sch_start(r.sch) == 0);
    assert(sch_wait(r.sch, 0, &ts) == 1 && ts == AV_NOPTS_VALUE);
    assert(sch_stop(r.sch, &ts) == 0 && ts == AV_NOPTS_VALUE);
    sch_free(&r.sch);
    puts("empty schedule");

    r.sch = sch_alloc();
    assert(sch_add_filtergraph(r.sch, 1, 0, idle, &r) == 0);
    assert(sch_start(r.sch) == AVERROR(EINVAL));
    ts = 17;
    assert(sch_stop(r.sch, &ts) == 0 && ts == 17);
    sch_free(&r.sch);
    puts("disconnected input");

    r.sch = sch_alloc();
    for (int i = 0; i < 3; i++)
        assert(sch_add_filtergraph(r.sch, 1, 1, idle, &r) == i);
    for (int i = 0; i < 3; i++)
        assert(sch_connect(r.sch, SCH_FILTER_OUT(i, 0), SCH_FILTER_IN((i + 1) % 3, 0)) == 0);
    assert(sch_start(r.sch) == AVERROR(EINVAL));
    sch_free(&r.sch);
    puts("three-filter cycle");

    r.sch = sch_alloc();
    connected(&r, refuse);
    assert(sch_start(r.sch) == AVERROR(EIO));
    ts = 17;
    assert(sch_stop(r.sch, &ts) == 0 && ts == 17);
    sch_free(&r.sch);
    puts("mux startup rollback");

    r.sch = sch_alloc();
    connected(&r, idle);
    assert(sch_start(r.sch) == 0);
    pthread_mutex_lock(&r.lock);
    while (!r.received)
        pthread_cond_wait(&r.first, &r.lock);
    pthread_mutex_unlock(&r.lock);
    assert(sch_stop(r.sch, &ts) == AVERROR_EXIT);
    assert(ts >= 1000);
    sch_free(&r.sch);
    puts("active packet stream cancellation");
    delayed(&r, 0);
    puts("delayed mux, FIFO growth, EOF and mixed-time-base order");
    delayed(&r, 1);
    puts("pre-mux buffer refusal");
    pthread_cond_destroy(&r.first);
    pthread_mutex_destroy(&r.lock);
    return 0;
}
