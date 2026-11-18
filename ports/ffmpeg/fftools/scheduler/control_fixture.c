/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe the scheduler at actual pthread and FFmpeg queue boundaries. */
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include "fftools/thread_queue.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

static int observed_wait(pthread_cond_t *, pthread_mutex_t *);
static int observed_signal(pthread_cond_t *);
static int observed_lock(pthread_mutex_t *);
static void observed_finish(ThreadQueue *, unsigned);
static ThreadQueue *allocate_queue(unsigned, size_t, enum ThreadQueueType);
static char *duplicate_name(const char *);
#define pthread_cond_wait   observed_wait
#define pthread_cond_signal observed_signal
#define pthread_mutex_lock  observed_lock
#define tq_receive_finish   observed_finish
#define tq_alloc            allocate_queue
#define av_strdup           duplicate_name
#include TARGET_SCHEDULER_SOURCE
#undef pthread_cond_wait
#undef pthread_cond_signal
#undef pthread_mutex_lock
#undef tq_receive_finish
#undef tq_alloc
#undef av_strdup

static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static SchWaiter *watched_waiter;
static pthread_mutex_t *watched_lock;
static ThreadQueue *watched_queue;
static int waits, signals, attempts, finished, expected_choke;
static char **name_address;
static int refuse_queue;

static void record(int *event)
{
    pthread_mutex_lock(&gate);
    ++*event;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&gate);
}

static void await_event(int *event, int count)
{
    pthread_mutex_lock(&gate);
    while (*event < count)
        pthread_cond_wait(&changed, &gate);
    pthread_mutex_unlock(&gate);
}

static int observed_wait(pthread_cond_t *cond, pthread_mutex_t *lock)
{
    if (watched_waiter && cond == &watched_waiter->cond)
        record(&waits);
    return pthread_cond_wait(cond, lock);
}

static int observed_signal(pthread_cond_t *cond)
{
    if (watched_waiter && cond == &watched_waiter->cond) {
        av_assert0(pthread_mutex_trylock(&watched_waiter->lock) == EBUSY);
        av_assert0(atomic_load(&watched_waiter->choked) == expected_choke);
        ++signals;
    }
    return pthread_cond_signal(cond);
}

static int observed_lock(pthread_mutex_t *lock)
{
    if (lock == watched_lock)
        record(&attempts);
    return pthread_mutex_lock(lock);
}

static void observed_finish(ThreadQueue *queue, unsigned port)
{
    tq_receive_finish(queue, port);
    if (queue == watched_queue) {
        av_assert0(port == 0);
        record(&finished);
    }
}

static ThreadQueue *allocate_queue(unsigned streams, size_t size, enum ThreadQueueType type)
{
    if (refuse_queue) {
        refuse_queue = 0;
        return NULL;
    }
    return tq_alloc(streams, size, type);
}

static char *duplicate_name(const char *name)
{
    if (name_address)
        av_assert0(!*name_address);
    return !strcmp(name, "allocation failure") ? NULL : av_strdup(name);
}

static void *wait_thread(void *arg)
{
    return (void *)(intptr_t)waiter_wait(arg, watched_waiter);
}

static void set_choke(SchWaiter *w, int value)
{
    int before = signals;
    expected_choke = value;
    waiter_set(w, value);
    av_assert0(signals == before + 1);
}

static void waiter_case(int terminate)
{
    Scheduler *s = sch_alloc();
    SchWaiter w = { 0 };
    pthread_t thread;
    void *result;
    int previous = waits;
    av_assert0(s && !waiter_init(&w));
    watched_waiter = &w;
    set_choke(&w, 1);
    av_assert0(!pthread_create(&thread, NULL, wait_thread, s));
    await_event(&waits, previous + 1);
    set_choke(&w, 1);
    await_event(&waits, previous + 2);
    if (terminate)
        atomic_store(&s->terminate, 1);
    set_choke(&w, terminate);
    av_assert0(!pthread_join(thread, &result));
    av_assert0((intptr_t)result == terminate);
    set_choke(&w, 0);
    av_assert0(waiter_wait(s, &w) == 0);
    watched_waiter = NULL;
    waiter_uninit(&w);
    sch_free(&s);
    printf("waiter terminate=%d signals=4 repeated-choke=1 fast-path=0\n", terminate);
}

static void filename_case(void)
{
    Scheduler *s = sch_alloc();
    char name[] = "first.sdp";
    name_address = &s->sdp_filename;
    av_assert0(!sch_sdp_filename(s, name));
    name[0] = 'X';
    av_assert0(!strcmp(s->sdp_filename, "first.sdp"));
    av_assert0(!sch_sdp_filename(s, "") && !*s->sdp_filename);
    av_assert0(sch_sdp_filename(s, "allocation failure") == AVERROR(ENOMEM));
    av_assert0(!s->sdp_filename);
    av_assert0(!sch_sdp_filename(s, "next.sdp") && !strcmp(s->sdp_filename, "next.sdp"));
    name_address = NULL;
    sch_free(&s);
    puts("sdp copied=1 empty=1 allocation=-12 old-cleared=1 recovered=1");
}

static int unused_task(void *arg) { return 0; }

static void remove_case(int fail)
{
    Scheduler *s = sch_alloc();
    SchFilterGraph *f;
    const unsigned char cleared[sizeof(f->task)] = { 0 };
    refuse_queue = fail;
    av_assert0(sch_add_filtergraph(s, 2, 3, unused_task, s) == (fail ? AVERROR(ENOMEM) : 0));
    f = &s->filters[0];
    av_assert0(f->nb_inputs == 2 && f->inputs && f->nb_outputs == 3 && f->outputs);
    av_assert0(!!f->queue == !fail && f->task.func == unused_task);
    sch_remove_filtergraph(s, 0);
    av_assert0(!memcmp(&f->task, cleared, sizeof(cleared)) && f->task_exited == 1);
    av_assert0(!f->queue && !f->inputs && !f->outputs && !f->nb_inputs && !f->nb_outputs);
    sch_remove_filtergraph(s, 0);
    waiter_set(&f->waiter, 1);
    av_assert0(atomic_load(&f->waiter.choked));
    waiter_set(&f->waiter, 0);
    sch_free(&s);
    av_assert0(!s);
    printf("remove queue-failure=%d retired=1 repeated=1 waiter-live=1 freed=1\n", fail);
}

static void *choke_filter(void *arg)
{
    sch_filter_choke_inputs(arg, 0);
    return NULL;
}

static void filter_case(void)
{
    Scheduler *s = sch_alloc();
    pthread_t thread;
    AVFrame *f = av_frame_alloc();
    unsigned input = 0;
    int previous = attempts;
    av_assert0(sch_add_filtergraph(s, 2, 1, unused_task, s) == 0);
    atomic_store(&s->last_dts, 13);
    watched_lock = &s->schedule_lock;
    pthread_mutex_lock(watched_lock);
    av_assert0(!pthread_create(&thread, NULL, choke_filter, s));
    await_event(&attempts, previous + 1);
    av_assert0(s->filters[0].best_input == 0 && atomic_load(&s->last_dts) == 13);
    pthread_mutex_unlock(watched_lock);
    av_assert0(!pthread_join(thread, NULL));
    av_assert0(s->filters[0].best_input == 2 && atomic_load(&s->last_dts) == AV_NOPTS_VALUE);
    watched_lock = NULL;
    f->format = AV_PIX_FMT_GRAY8;
    f->width = f->height = 1;
    av_assert0(!av_frame_get_buffer(f, 0));
    f->data[0][0] = 42;
    av_assert0(!tq_send(s->filters[0].queue, 1, f));
    av_assert0(!sch_filter_receive(s, 0, &input, f));
    av_assert0(input == 1 && s->filters[0].best_input == 0 && f->data[0][0] == 42);
    av_frame_free(&f);
    sch_free(&s);
    puts("filter locked=1 control=2 actual-input=1 selected=0 frame=42");
}

static void *finish_mux(void *arg)
{
    sch_mux_receive_finish(arg, 0, 0);
    return NULL;
}

static void mux_case(void)
{
    Scheduler *s = sch_alloc();
    pthread_t thread;
    AVPacket *p = av_packet_alloc();
    int previous = attempts;
    av_assert0(!sch_add_demux(s, unused_task, s));
    av_assert0(!sch_add_demux_stream(s, 0));
    av_assert0(!sch_add_mux(s, unused_task, unused_task, s, 0, 0));
    for (unsigned i = 0; i < 2; ++i) {
        av_assert0(sch_add_mux_stream(s, 0) == i);
        av_assert0(!sch_connect(s, SCH_DSTREAM(0, 0), SCH_MSTREAM(0, i)));
        s->mux[0].streams[i].last_dts = i ? 900 : 400;
    }
    av_assert0(!queue_alloc(&s->mux[0].queue, 2, 2, QUEUE_PACKETS));
    watched_queue = s->mux[0].queue;
    watched_lock = &s->schedule_lock;
    pthread_mutex_lock(watched_lock);
    av_assert0(!pthread_create(&thread, NULL, finish_mux, s));
    await_event(&attempts, previous + 1);
    av_assert0(finished == 1 && !s->mux[0].streams[0].source_finished);
    av_assert0(!av_new_packet(p, 1));
    p->data[0] = 73;
    av_assert0(tq_send(watched_queue, 0, p) == AVERROR_EOF && p->data[0] == 73);
    pthread_mutex_unlock(watched_lock);
    av_assert0(!pthread_join(thread, NULL));
    av_assert0(s->mux[0].streams[0].source_finished && !s->mux[0].streams[1].source_finished);
    av_assert0(atomic_load(&s->last_dts) == 900);
    av_assert0(!tq_send(watched_queue, 1, p));
    av_assert0(!sch_mux_receive(s, 0, p) && p->stream_index == 1 && p->data[0] == 73);
    watched_queue = NULL;
    watched_lock = NULL;
    av_packet_free(&p);
    sch_free(&s);
    puts("mux queue-eof-before-lock=1 source-finished-after-lock=1 trailing=900 sibling=73");
}

int main(void)
{
    waiter_case(0);
    waiter_case(1);
    filename_case();
    remove_case(0);
    remove_case(1);
    filter_case();
    mux_case();
    return 0;
}
