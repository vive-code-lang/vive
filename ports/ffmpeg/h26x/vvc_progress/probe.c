/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <stddef.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/executor.h"
#include "libavutil/thread.h"

static int refuse, locks, conds;
static int init_lock(AVMutex *m)
{
    int ret = (refuse & 1) ? EINVAL : ff_mutex_init(m, NULL);
    locks += ret == 0;
    return ret;
}
static int init_cond(AVCond *c)
{
    int ret = (refuse & 2) ? EINVAL : ff_cond_init(c, NULL);
    conds += ret == 0;
    return ret;
}
static void destroy_lock(AVMutex *m) { --locks; ff_mutex_destroy(m); }
static void destroy_cond(AVCond *c) { --conds; ff_cond_destroy(c); }
#undef ff_mutex_init
#undef ff_cond_init
#undef ff_mutex_destroy
#undef ff_cond_destroy
#define ff_mutex_init(m, attr) init_lock(m)
#define ff_cond_init(c, attr) init_cond(c)
#define ff_mutex_destroy(m) destroy_lock(m)
#define ff_cond_destroy(c) destroy_cond(c)
#include "libavcodec/vvc/refs.c"

typedef struct Scenario Scenario;
typedef struct Event {
    VVCProgressListener listener;
    Scenario *scenario;
    char name;
    int first;
} Event;

struct Scenario {
    VVCFrame frame;
    char trace[32];
    unsigned size;
};

static void record(VVCProgressListener *l)
{
    Event *e = (Event *)l;
    Scenario *s = e->scenario;
    s->trace[s->size++] = e->name;
    if (e->name == 'a' && e->first) {
        e->first = 0;
        e->listener.y = 3;
        ff_vvc_add_progress_listener(&s->frame, &e->listener);
        ff_vvc_report_progress(&s->frame, VVC_PROGRESS_MV, 11);
    }
}

static void attach(Scenario *s, Event *e, char name, VVCProgress kind, int row)
{
    *e = (Event){.name = name, .scenario = s, .first = 1,
                 .listener = {.vp = kind, .y = row, .progress_done = record}};
    ff_vvc_add_progress_listener(&s->frame, &e->listener);
}

static atomic_int fired;
static void release(VVCProgressListener *listener)
{
    atomic_fetch_add(&fired, 1);
    free(listener);
}

static void owned_waiter(VVCFrame *f, VVCProgress kind, int row)
{
    VVCProgressListener *l = malloc(sizeof(*l));
    *l = (VVCProgressListener){.vp = kind, .y = row, .progress_done = release};
    ff_vvc_add_progress_listener(f, l);
}

typedef struct RecycledFrame {
    VVCProgressListener motion, pixel;
    VVCFrame *frame;
} RecycledFrame;

static void counted(VVCProgressListener *l) { atomic_fetch_add(&fired, 1); }
static void replace_tracker(VVCProgressListener *l)
{
    RecycledFrame *r = (RecycledFrame *)l;
    FrameProgress *old = r->frame->progress;
    r->frame->progress = alloc_progress();
    av_refstruct_unref(&old);
    ff_vvc_add_progress_listener(r->frame, &r->pixel);
}

static void *register_rows(void *opaque)
{
    for (int i = 0; i < 256; i++)
        owned_waiter(opaque, i & 1, i - 1);
    return NULL;
}

static void *publish_rows(void *opaque)
{
    for (int i = 0; i < 256; i += 3) {
        ff_vvc_report_progress(opaque, i & 1, i);
        ff_vvc_report_progress(opaque, i & 1, i - 1);
    }
    return NULL;
}

typedef struct WaitTask {
    VVCProgressListener listener;
    FFTask task;
    FFExecutor *executor;
} WaitTask;

static WaitTask *task_owner(const FFTask *task)
{
    return (WaitTask *)((char *)task - offsetof(WaitTask, task));
}
static int retire(FFTask *t, void *local, void *user)
{
    atomic_fetch_add(&fired, 1);
    free(task_owner(t));
    return 0;
}
static void schedule(VVCProgressListener *listener)
{
    WaitTask *t = (WaitTask *)listener;
    ff_executor_execute(t->executor, &t->task);
}

/* The normal FFExecutor can run a newly-ready task on the callback's
 * own thread. The task retires its embedded listener as it finishes. */
static void run_executor(VVCFrame *frame)
{
    FFTaskCallbacks callbacks = {.user_data = frame, .local_context_size = 1,
                                 .priorities = 1, .run = retire};
    FFExecutor *e = ff_executor_alloc(&callbacks, 0);
    WaitTask *t = calloc(1, sizeof(*t));
    t->executor = e;
    t->listener = (VVCProgressListener){.vp = VVC_PROGRESS_PIXEL, .y = 4, .progress_done = schedule};
    ff_vvc_add_progress_listener(frame, &t->listener);
    ff_vvc_report_progress(frame, VVC_PROGRESS_PIXEL, 5);
    ff_executor_free(&e);
}

int main(int argc, char **argv)
{
    Scenario s = {0};
    if (argc != 2)
        return 1;
    if (!strcmp(argv[1], "allocation")) {
        for (refuse = 0; refuse < 4; refuse++) {
            FrameProgress *p = alloc_progress();
            if (!!p != !refuse)
                return 1;
            av_refstruct_unref(&p);
            if (locks || conds)
                return 1;
        }
        av_max_alloc(1);
        FrameProgress *p = alloc_progress();
        av_max_alloc(INT_MAX);
        return p != NULL || locks || conds;
    }
    s.frame.progress = alloc_progress();
    if (!s.frame.progress)
        return 1;
    if (!strcmp(argv[1], "release")) {
        owned_waiter(&s.frame, VVC_PROGRESS_PIXEL, 0);
        ff_vvc_report_progress(&s.frame, VVC_PROGRESS_PIXEL, 1);
        printf("%d\n", atomic_load(&fired));
    } else if (!strcmp(argv[1], "executor")) {
        run_executor(&s.frame);
        printf("%d\n", atomic_load(&fired));
    } else if (!strcmp(argv[1], "recycle")) {
        RecycledFrame r = {.frame = &s.frame,
                           .motion = {.vp = VVC_PROGRESS_MV, .y = 1, .progress_done = replace_tracker},
                           .pixel = {.vp = VVC_PROGRESS_PIXEL, .y = 1, .progress_done = counted}};
        ff_vvc_add_progress_listener(&s.frame, &r.motion);
        ff_vvc_report_frame_finished(&s.frame);
        printf("%d\n", atomic_load(&fired));
    } else if (!strcmp(argv[1], "race")) {
        pthread_t producer, reporter;
        pthread_create(&producer, NULL, register_rows, &s.frame);
        pthread_create(&reporter, NULL, publish_rows, &s.frame);
        pthread_join(producer, NULL);
        pthread_join(reporter, NULL);
        ff_vvc_report_frame_finished(&s.frame);
        printf("%d\n", atomic_load(&fired));
    } else if (!strcmp(argv[1], "reentry")) {
        Event events[6];
        attach(&s, &events[0], 'i', VVC_PROGRESS_PIXEL, -1);
        attach(&s, &events[1], 'c', VVC_PROGRESS_PIXEL, 8);
        attach(&s, &events[2], 'a', VVC_PROGRESS_PIXEL, 1);
        attach(&s, &events[3], 'b', VVC_PROGRESS_PIXEL, 1);
        attach(&s, &events[4], 'm', VVC_PROGRESS_MV, 10);
        ff_vvc_report_progress(&s.frame, VVC_PROGRESS_PIXEL, 1);
        ff_vvc_report_progress(&s.frame, VVC_PROGRESS_PIXEL, 2);
        ff_vvc_report_progress(&s.frame, VVC_PROGRESS_PIXEL, 0);
        ff_vvc_report_progress(&s.frame, VVC_PROGRESS_PIXEL, 4);
        ff_vvc_report_progress(&s.frame, VVC_PROGRESS_PIXEL, 9);
        attach(&s, &events[5], 'z', VVC_PROGRESS_MV, INT_MAX - 1);
        ff_vvc_report_frame_finished(&s.frame);
        puts(s.trace);
    }
    av_refstruct_unref(&s.frame.progress);
    return locks || conds;
}
