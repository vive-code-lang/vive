/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVSLICE_LOCAL
#include VIVE_AVSLICE_LOCAL
#else
#include <vive_slicethread.h>
#endif

typedef void (*SliceJob)(void *, int, int, int, int);
typedef void (*SliceMain)(void *);
typedef struct SliceCreate { void *priv; SliceJob job; SliceMain main; } SliceCreate;
static AVSliceThread *vs_ctx(uint64_t h) { return (AVSliceThread *)(uintptr_t)h; }
static WorkerContext *vs_worker(uint64_t h) { return (WorkerContext *)(uintptr_t)h; }
static void *attribute_align_arg vs_thread(void *worker)
{
    av_assert0(vive_avslice_worker((uintptr_t)worker));
    return NULL;
}

bool ff_vs_job_counts(uint64_t ctx, uint64_t *jobs, uint64_t *active)
{
    *jobs = vs_ctx(ctx)->nb_jobs;
    *active = vs_ctx(ctx)->nb_active_threads;
    return true;
}
bool ff_vs_ticket(uint64_t ctx, uint64_t first, uint64_t *n)
{
    AVSliceThread *p = vs_ctx(ctx);
    *n = atomic_fetch_add_explicit(first ? &p->first_job : &p->current_job, 1, memory_order_acq_rel);
    return true;
}
bool ff_vs_job(uint64_t ctx, uint64_t index, uint64_t lane, uint64_t jobs, uint64_t active)
{
    AVSliceThread *p = vs_ctx(ctx);
    p->worker_func(p->priv, (int)index, (int)lane, (int)jobs, (int)active);
    return true;
}
bool ff_vs_main(uint64_t ctx) { vs_ctx(ctx)->main_func(vs_ctx(ctx)->priv); return true; }
bool ff_vs_pool(uint64_t ctx, uint64_t *threads, uint64_t *main)
{
    *threads = vs_ctx(ctx)->nb_threads;
    *main = !!vs_ctx(ctx)->main_func;
    return true;
}
bool ff_vs_jobs(uint64_t ctx, uint64_t jobs, uint64_t active)
{
    vs_ctx(ctx)->nb_jobs = (int)jobs;
    vs_ctx(ctx)->nb_active_threads = (int)active;
    return true;
}
bool ff_vs_reset_ticket(uint64_t ctx, uint64_t first, uint64_t value)
{
    AVSliceThread *p = vs_ctx(ctx);
    atomic_store_explicit(first ? &p->first_job : &p->current_job, (unsigned)value, memory_order_relaxed);
    return true;
}
bool ff_vs_at(uint64_t ctx, uint64_t index, uint64_t *worker)
{
    *worker = (uintptr_t)&vs_ctx(ctx)->workers[index];
    return true;
}
bool ff_vs_gate(uint64_t worker, uint64_t *ctx, uint64_t *mutex, uint64_t *cond, uint64_t *ready)
{
    WorkerContext *w = vs_worker(worker);
    *ctx = (uintptr_t)w->ctx;
    *mutex = (uintptr_t)&w->mutex;
    *cond = (uintptr_t)&w->cond;
    *ready = (uintptr_t)&w->done;
    return true;
}
bool ff_vs_completion(uint64_t ctx, uint64_t *mutex, uint64_t *cond, uint64_t *ready)
{
    AVSliceThread *p = vs_ctx(ctx);
    *mutex = (uintptr_t)&p->done_mutex;
    *cond = (uintptr_t)&p->done_cond;
    *ready = (uintptr_t)&p->done;
    return true;
}
bool ff_vs_flag(uint64_t address, uint64_t *value) { *value = *(int *)(uintptr_t)address; return true; }
bool ff_vs_set_flag(uint64_t address, uint64_t value) { *(int *)(uintptr_t)address = (int)value; return true; }
bool ff_vs_stopping(uint64_t ctx, uint64_t *yes) { *yes = vs_ctx(ctx)->finished; return true; }
bool ff_vs_stop(uint64_t ctx) { vs_ctx(ctx)->finished = 1; return true; }
bool ff_vs_lock(uint64_t mutex) { pthread_mutex_lock((pthread_mutex_t *)(uintptr_t)mutex); return true; }
bool ff_vs_unlock(uint64_t mutex) { pthread_mutex_unlock((pthread_mutex_t *)(uintptr_t)mutex); return true; }
bool ff_vs_wait(uint64_t cond, uint64_t mutex)
{
    pthread_cond_wait((pthread_cond_t *)(uintptr_t)cond, (pthread_mutex_t *)(uintptr_t)mutex);
    return true;
}
bool ff_vs_signal(uint64_t cond) { pthread_cond_signal((pthread_cond_t *)(uintptr_t)cond); return true; }
bool ff_vs_context(uint64_t slot, uint64_t *ctx) { *ctx = (uintptr_t)*(AVSliceThread **)(uintptr_t)slot; return true; }
bool ff_vs_destroy(uint64_t object, uint64_t condition)
{
    if (condition) pthread_cond_destroy((pthread_cond_t *)(uintptr_t)object);
    else pthread_mutex_destroy((pthread_mutex_t *)(uintptr_t)object);
    return true;
}
bool ff_vs_join(uint64_t worker) { pthread_join(vs_worker(worker)->thread, NULL); return true; }
bool ff_vs_free_workers(uint64_t ctx) { av_freep(&vs_ctx(ctx)->workers); return true; }
bool ff_vs_free(uint64_t slot) { av_freep((void *)(uintptr_t)slot); return true; }
bool ff_vs_cpus(uint64_t *n) { *n = (uint32_t)av_cpu_count(); return true; }
bool ff_vs_new(uint64_t slot, uint64_t *ctx)
{
    AVSliceThread **p = (AVSliceThread **)(uintptr_t)slot;
    *p = av_mallocz(sizeof(**p));
    *ctx = (uintptr_t)*p;
    return true;
}
bool ff_vs_workers(uint64_t ctx, uint64_t count, uint64_t *ok)
{
    vs_ctx(ctx)->workers = av_calloc(count, sizeof(WorkerContext));
    *ok = !!vs_ctx(ctx)->workers;
    return true;
}
bool ff_vs_install(uint64_t ctx, uint64_t call, uint64_t count)
{
    const SliceCreate *args = (const SliceCreate *)(uintptr_t)call;
    AVSliceThread *p = vs_ctx(ctx);
    p->priv = args->priv;
    p->worker_func = args->job;
    p->main_func = args->main;
    p->nb_threads = (int)count;
    p->nb_active_threads = p->nb_jobs = p->finished = 0;
    return true;
}
bool ff_vs_init_ticket(uint64_t ctx, uint64_t first)
{
    AVSliceThread *p = vs_ctx(ctx);
    atomic_init(first ? &p->first_job : &p->current_job, 0);
    return true;
}
bool ff_vs_init(uint64_t object, uint64_t condition, uint64_t *rc)
{
    int err = condition ? pthread_cond_init((pthread_cond_t *)(uintptr_t)object, NULL)
                        : pthread_mutex_init((pthread_mutex_t *)(uintptr_t)object, NULL);
    *rc = (uint32_t)AVERROR(err);
    return true;
}
bool ff_vs_set_threads(uint64_t ctx, uint64_t threads) { vs_ctx(ctx)->nb_threads = (int)threads; return true; }
bool ff_vs_bind(uint64_t worker, uint64_t ctx) { vs_worker(worker)->ctx = vs_ctx(ctx); return true; }
bool ff_vs_launch(uint64_t worker, uint64_t *rc)
{
    WorkerContext *w = vs_worker(worker);
    *rc = (uint32_t)AVERROR(pthread_create(&w->thread, NULL, vs_thread, w));
    return true;
}

av_cold int avpriv_slicethread_create(AVSliceThread **slot, void *priv, SliceJob worker,
                                      SliceMain main, int count)
{
    const SliceCreate call = {priv, worker, main};
    uint64_t rc;
    av_assert0(count >= 0);
    av_assert0(vive_avslice_create((uintptr_t)slot, (uintptr_t)&call, (uint32_t)count,
                                  !!main, MAX_AUTO_THREADS, (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}
void avpriv_slicethread_execute(AVSliceThread *ctx, int jobs, int main)
{
    av_assert0(jobs > 0);
    av_assert0(vive_avslice_execute((uintptr_t)ctx, (uint32_t)jobs, !!main));
}
av_cold void avpriv_slicethread_free(AVSliceThread **slot)
{
    av_assert0(vive_avslice_free((uintptr_t)slot));
}
