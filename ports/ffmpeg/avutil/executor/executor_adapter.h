/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVEXEC_LOCAL
#include VIVE_AVEXEC_LOCAL
#else
#include <vive_executor.h>
#endif

#include "libavutil/avassert.h"
#include <string.h>
#include <vive_codec_task_queue.h>

typedef struct ThreadInfo { AVExecutor *e; ExecutorThread thread; } ThreadInfo;
struct AVExecutor {
    union { AVTaskCallbacks ordered; ViveCodecQueue fifo; } cb;
    int thread_count;
    bool ranked, recursive;
    ThreadInfo *threads;
    uint8_t *local_contexts;
    AVMutex lock;
    AVCond cond;
    int die;
    AVTask *tasks;
    void *buckets;
};
static AVExecutor *ve_ctx(uint64_t h) { return (AVExecutor *)(uintptr_t)h; }
static AVTask *ve_task(uint64_t h) { return (AVTask *)(uintptr_t)h; }
static int ve_size(const AVExecutor *e)
{
    return e->ranked ? e->cb.fifo.local_context_size : e->cb.ordered.local_context_size;
}
#if HAVE_THREADS
static void *ve_thread(void *worker)
{
    av_assert0(vive_avexec_worker((uintptr_t)worker));
    return NULL;
}
#endif

bool ff_ex_head(uint64_t executor, uint64_t *link) { *link = (uintptr_t)&ve_ctx(executor)->tasks; return true; }
bool ff_ex_read(uint64_t link, uint64_t *task) { *task = (uintptr_t)*(AVTask **)(uintptr_t)link; return true; }
bool ff_ex_next(uint64_t task, uint64_t *link) { *link = (uintptr_t)&ve_task(task)->next; return true; }
bool ff_ex_write(uint64_t link, uint64_t task) { *(AVTask **)(uintptr_t)link = ve_task(task); return true; }
bool ff_ex_higher(uint64_t executor, uint64_t a, uint64_t b, uint64_t *yes)
{
    *yes = !!ve_ctx(executor)->cb.ordered.priority_higher(ve_task(a),ve_task(b));
    return true;
}
bool ff_ex_ready(uint64_t executor, uint64_t task, uint64_t *yes)
{
    AVTaskCallbacks *cb = &ve_ctx(executor)->cb.ordered;
    *yes = !!cb->ready(ve_task(task),cb->user_data);
    return true;
}
bool ff_ex_run(uint64_t executor, uint64_t task, uint64_t local)
{
    AVExecutor *e = ve_ctx(executor);
    if (e->ranked)
        e->cb.fifo.run((struct FFTask *)(uintptr_t)task, (void *)(uintptr_t)local, e->cb.fifo.user_data);
    else
        e->cb.ordered.run(ve_task(task), (void *)(uintptr_t)local, e->cb.ordered.user_data);
    return true;
}
bool ff_ex_count(uint64_t executor, uint64_t *n) { *n = ve_ctx(executor)->thread_count; return true; }
bool ff_ex_lock(uint64_t executor) { ff_mutex_lock(&ve_ctx(executor)->lock); return true; }
bool ff_ex_unlock(uint64_t executor) { ff_mutex_unlock(&ve_ctx(executor)->lock); return true; }
bool ff_ex_wait(uint64_t executor) { ff_cond_wait(&ve_ctx(executor)->cond, &ve_ctx(executor)->lock); return true; }
bool ff_ex_signal(uint64_t executor) { ff_cond_signal(&ve_ctx(executor)->cond); return true; }
bool ff_ex_broadcast(uint64_t executor) { ff_cond_broadcast(&ve_ctx(executor)->cond); return true; }
bool ff_ex_dying(uint64_t executor, uint64_t *yes) { *yes = ve_ctx(executor)->die; return true; }
bool ff_ex_stop(uint64_t executor) { ve_ctx(executor)->die = 1; return true; }
bool ff_ex_reader(uint64_t worker, uint64_t *executor, uint64_t *local)
{
    const ThreadInfo *t = (const ThreadInfo *)(uintptr_t)worker;
    AVExecutor *e = t->e;
    *executor = (uintptr_t)e;
    *local = (uintptr_t)(e->local_contexts+(t-e->threads)*ve_size(e));
    return true;
}
bool ff_ex_recursive(uint64_t executor, uint64_t *nested) { *nested = ve_ctx(executor)->recursive; return true; }
bool ff_ex_reenter(uint64_t executor, uint64_t nested) { ve_ctx(executor)->recursive = !!nested; return true; }
bool ff_ex_locals(uint64_t executor, uint64_t *local) { *local = (uintptr_t)ve_ctx(executor)->local_contexts; return true; }
bool ff_ex_join(uint64_t executor, uint64_t i)
{
    executor_thread_join(ve_ctx(executor)->threads[i].thread,NULL);
    return true;
}
bool ff_ex_destroy(uint64_t executor, uint64_t cond)
{
    if (cond) ff_cond_destroy(&ve_ctx(executor)->cond);
    else ff_mutex_destroy(&ve_ctx(executor)->lock);
    return true;
}
bool ff_ex_free_storage(uint64_t executor, uint64_t field)
{
    AVExecutor *e = ve_ctx(executor);
    switch (field) {
    case 0: av_free(e->threads); break;
    case 1: av_free(e->buckets); break;
    case 2: av_free(e->local_contexts); break;
    default: av_free(e);
    }
    return true;
}
bool ff_ex_load(uint64_t slot, uint64_t *executor)
{
    AVExecutor *e;
    memcpy(&e, (const void *)(uintptr_t)slot, sizeof(e));
    *executor = (uintptr_t)e;
    return true;
}
bool ff_ex_clear(uint64_t slot)
{
    AVExecutor *empty = NULL;
    memcpy((void *)(uintptr_t)slot, &empty, sizeof(empty));
    return true;
}
bool ff_ex_callbacks(uint64_t table, uint64_t ranked, uint64_t *user, uint64_t *ready, uint64_t *run, uint64_t *higher)
{
    if (ranked) {
        const ViveCodecQueue *cb = (const ViveCodecQueue *)(uintptr_t)table;
        *user = !!cb->user_data;
        *ready = 0;
        *run = !!cb->run;
        *higher = !!cb->priorities;
    } else {
        const AVTaskCallbacks *cb = (const AVTaskCallbacks *)(uintptr_t)table;
        *user = !!cb->user_data;
        *ready = !!cb->ready;
        *run = !!cb->run;
        *higher = !!cb->priority_higher;
    }
    return true;
}
bool ff_ex_alloc(uint64_t table, uint64_t ranked, uint64_t *executor)
{
    AVExecutor *e = av_mallocz(sizeof(*e));
    if (e) {
        e->ranked = !!ranked;
        if (ranked) e->cb.fifo = *(const ViveCodecQueue *)(uintptr_t)table;
        else e->cb.ordered = *(const AVTaskCallbacks *)(uintptr_t)table;
    }
    *executor = (uintptr_t)e;
    return true;
}
bool ff_ex_storage(uint64_t executor, uint64_t count, uint64_t local, uint64_t *ok)
{
    AVExecutor *e = ve_ctx(executor);
    if (local) {
        e->local_contexts = av_calloc(count, ve_size(e));
        *ok = !!e->local_contexts;
    } else {
        e->threads = av_calloc(count, sizeof(*e->threads));
        *ok = !!e->threads;
    }
    return true;
}
bool ff_ex_new_buckets(uint64_t executor, uint64_t *ok)
{
    AVExecutor *e = ve_ctx(executor);
    e->buckets = av_calloc(e->cb.fifo.priorities, e->cb.fifo.bucket_size);
    *ok = !!e->buckets;
    return true;
}
bool ff_ex_ranked(uint64_t executor, uint64_t *mode) { *mode = ve_ctx(executor)->ranked; return true; }
bool ff_ex_bucket_take(uint64_t executor, uint64_t *task)
{
    AVExecutor *e = ve_ctx(executor);
    *task = (uintptr_t)e->cb.fifo.take(e->buckets, e->cb.fifo.priorities);
    return true;
}
bool ff_ex_bucket_push(uint64_t executor, uint64_t task)
{
    AVExecutor *e = ve_ctx(executor);
    e->cb.fifo.push(e->buckets, e->cb.fifo.priorities, (struct FFTask *)(uintptr_t)task);
    return true;
}
bool ff_ex_init(uint64_t executor, uint64_t cond, uint64_t *ok)
{
    AVExecutor *e = ve_ctx(executor);
    *ok = !(cond ? ff_cond_init(&e->cond, NULL) : ff_mutex_init(&e->lock, NULL));
    return true;
}
bool ff_ex_start(uint64_t executor, uint64_t i, uint64_t *ok)
{
    AVExecutor *e = ve_ctx(executor);
    ThreadInfo *t = &e->threads[i];
    t->e = e;
    *ok = !executor_thread_create(&t->thread, NULL, ve_thread, t);
    return true;
}
bool ff_ex_set_count(uint64_t executor, uint64_t n) { ve_ctx(executor)->thread_count = (int)n; return true; }

AVExecutor *av_executor_alloc(const AVTaskCallbacks *cb, int count)
{
    uint64_t ctx;
    av_assert0(vive_avexec_alloc((uintptr_t)cb, (uint32_t)count, 0, &ctx));
    return ve_ctx(ctx);
}
void *avpriv_vive_executor_alloc(const ViveCodecQueue *cb, int count)
{
    uint64_t ctx;
    av_assert0(vive_avexec_alloc((uintptr_t)cb, (uint32_t)count, 1, &ctx));
    return ve_ctx(ctx);
}
void av_executor_free(AVExecutor **executor)
{
    av_assert0(vive_avexec_free((uintptr_t)executor));
}
void avpriv_vive_executor_free(void *slot)
{
    av_assert0(vive_avexec_free((uintptr_t)slot));
}
void av_executor_execute(AVExecutor *executor, AVTask *task)
{
    av_assert0(vive_avexec_execute((uintptr_t)executor, (uintptr_t)task, HAVE_THREADS));
}
void avpriv_vive_executor_execute(void *executor, void *task)
{
    av_assert0(vive_avexec_execute((uintptr_t)executor, (uintptr_t)task, HAVE_THREADS));
}
