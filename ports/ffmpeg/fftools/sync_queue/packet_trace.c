/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the private queue state after the same sequence of public operations. */
#include SYNC_SOURCE
#include <inttypes.h>

static uint32_t draw(uint32_t *state)
{
    uint32_t x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return *state = x;
}

static void trace(unsigned seed)
{
    static const AVRational bases[] = { {1, 1000}, {1, 6}, {1001, 30000}, {1, 44100}, {2, 9} };
    uint32_t random = seed + 123;
    unsigned streams = 2 + draw(&random) % 3;
    SyncQueue *q = sq_alloc(SYNC_QUEUE_PACKETS, (int)(draw(&random) % 30000) - 300, NULL);
    AVPacket *p = av_packet_alloc();
    int64_t stamps[4] = {-7, -5, 0, 2};
    unsigned choices[4];
    av_assert0(p && q);
    for (unsigned i = 0; i < streams; i++) {
        choices[i] = draw(&random) % FF_ARRAY_ELEMS(bases);
        av_assert0(sq_add_stream(q, draw(&random) % 2) == i);
    }
    for (unsigned step = 0; step < 120; step++) {
        unsigned i = draw(&random) % streams;
        unsigned action = draw(&random) % 100;
        int ret = 0;
        av_packet_unref(p);
        if (action < 53) {
            av_assert0(av_new_packet(p, 1) == 0);
            p->data[0] = draw(&random) & 255;
            if (!av_container_fifo_can_read(q->streams[i].fifo) && !(draw(&random) % 11))
                choices[i] = draw(&random) % FF_ARRAY_ELEMS(bases);
            p->time_base = bases[choices[i]];
            stamps[i] += (int)(draw(&random) % 8) - 2;
            p->pts = (draw(&random) % 9) ? stamps[i] : AV_NOPTS_VALUE;
            p->duration = p->pts == AV_NOPTS_VALUE ? 0 : draw(&random) % 4;
            ret = sq_send(q, i, SQPKT(p));
            printf("send %u %u %d", step, i, ret);
        } else if (action < 95) {
            int sel = (action & 1) ? (int)i : -1;
            ret = sq_receive(q, sel, SQPKT(p));
            printf("receive %u %d %d", step, sel, ret);
            if (ret >= 0)
                printf(" pts=%"PRId64" tb=%d/%d duration=%"PRId64" byte=%u", p->pts, p->time_base.num,
                       p->time_base.den, p->duration, p->data[0]);
        } else if (action < 98) {
            unsigned max = draw(&random) % 15;
            sq_limit_frames(q, i, max);
            printf("limit %u %u %u", step, i, max);
        } else {
            ret = sq_send(q, i, SQPKT(NULL));
            printf("end %u %u %d", step, i, ret);
        }
        printf(" head=%d end=%d finished=%d", q->head_stream, q->head_finished_stream, q->finished);
        for (unsigned j = 0; j < streams; j++) {
            SyncQueueStream *s = &q->streams[j];
            printf(" [%"PRId64"@%d/%d %d %"PRIu64" %zu]", s->head_ts, s->tb.num, s->tb.den,
                   s->finished, s->frames_sent, av_container_fifo_can_read(s->fifo));
        }
        putchar('\n');
    }
    av_packet_free(&p);
    sq_free(&q);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i = 0; i < 96; i++)
        trace(i);
    return 0;
}
