/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdatomic.h>
#include <stdio.h>
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "libavutil/thread.h"
#include "libavutil/slicethread.h"

#if HAVE_THREADS
static unsigned step, fail_at, created, joined, mutexes, conds;
static int mutex_init(pthread_mutex_t *m, const pthread_mutexattr_t *a)
{
    if (++step == fail_at) return EAGAIN;
    return pthread_mutex_init(m,a);
}
static int cond_init(pthread_cond_t *c, const pthread_condattr_t *a)
{
    if (++step == fail_at) return EAGAIN;
    return pthread_cond_init(c,a);
}
static int create(pthread_t *t, const pthread_attr_t *a, void *(*f)(void *), void *v)
{
    if (++step == fail_at) return EAGAIN;
    int rc = pthread_create(t,a,f,v);
    if (!rc) created++;
    return rc;
}
static int join(pthread_t t, void **ret) { joined++; return pthread_join(t,ret); }
static int destroy_mutex(pthread_mutex_t *m) { mutexes++; return pthread_mutex_destroy(m); }
static int destroy_cond(pthread_cond_t *c) { conds++; return pthread_cond_destroy(c); }
#define pthread_mutex_init mutex_init
#define pthread_cond_init cond_init
#define pthread_create create
#define pthread_join join
#define pthread_mutex_destroy destroy_mutex
#define pthread_cond_destroy destroy_cond
#endif
#include "libavutil/slicethread.c"
#if HAVE_THREADS

typedef struct Batch {
    pthread_t caller;
    int total, active;
    atomic_int runs[43], first[8], main, by_caller;
} Batch;

static void job(void *opaque, int n, int lane, int total, int active)
{
    Batch *b = opaque;
    av_assert0(total == b->total && active == b->active && n >= 0 && n < total && lane >= 0 && lane < active);
    if (n < active) {
        av_assert0(n == lane);
        atomic_fetch_add(&b->first[lane],1);
    }
    atomic_fetch_add(&b->runs[n],1);
    if (pthread_equal(b->caller,pthread_self())) atomic_fetch_add(&b->by_caller,1);
}
static void main_job(void *opaque)
{
    Batch *b=opaque;
    av_assert0(pthread_equal(b->caller,pthread_self()));
    atomic_fetch_add(&b->main,1);
}
static void batches(int requested, int main)
{
    Batch b = {.caller = pthread_self()};
    AVSliceThread *p = NULL;
    int workers = avpriv_slicethread_create(&p,&b,job,main ? main_job : NULL,requested);
    av_assert0(workers >= 1 && workers <= 8 && p);
    const int sizes[] = {1,2,7,43,1,13};
    for (unsigned i=0;i<sizeof(sizes)/sizeof(*sizes);i++) {
        for (int run_main=0;run_main<2;run_main++) {
            b.total=sizes[i]; b.active=b.total<workers ? b.total : workers;
            for (int j=0;j<b.total;j++) atomic_store(&b.runs[j],0);
            for (int t=0;t<b.active;t++) atomic_store(&b.first[t],0);
            atomic_store(&b.main,0); atomic_store(&b.by_caller,0);
            avpriv_slicethread_execute(p,b.total,run_main);
            for (int j=0;j<b.total;j++) av_assert0(atomic_load(&b.runs[j])==1);
            for (int t=0;t<b.active;t++) av_assert0(atomic_load(&b.first[t])==1);
            av_assert0(atomic_load(&b.main)==(main && run_main));
            av_assert0((atomic_load(&b.by_caller)==0)==(main && run_main));
            printf("batch %d %d %d %d %d\n",workers,main,run_main,b.total,b.active);
        }
    }
    avpriv_slicethread_free(&p);
    avpriv_slicethread_free(&p);
    av_assert0(!p);
}

static void failed_creates(int main)
{
    unsigned steps = 2 + 3 * (3 + main);
    for (fail_at=1;fail_at<=steps;fail_at++) {
        AVSliceThread *pool = NULL;
        created=joined=step=mutexes=conds=0;
        int rc = avpriv_slicethread_create(&pool,NULL,job,main ? main_job : NULL,4);
        av_assert0(rc==AVERROR(EAGAIN) && !pool && created==joined);
        printf("partial %d %u %u %u %u\n",main,fail_at,joined,mutexes,conds);
    }
    fail_at=0;
}
#endif

int main(void)
{
#if HAVE_THREADS
    av_cpu_force_count(4);
    const int counts[] = {0,1,2,7};
    for (int main=0; main<2; main++) {
        for (unsigned i=0;i<sizeof(counts)/sizeof(*counts);i++) batches(counts[i],main);
        failed_creates(main);
    }
    for (int i=0;i<2;i++) {
        AVSliceThread *p=NULL;
        av_max_alloc(i ? sizeof(AVSliceThread) : 1);
        int rc=avpriv_slicethread_create(&p,NULL,job,NULL,8);
        av_max_alloc(SIZE_MAX);
        av_assert0(rc==AVERROR(ENOMEM) && !p);
        printf("alloc %d %d\n",i,rc);
    }
#else
    AVSliceThread *p=(void *)1;
    int rc=avpriv_slicethread_create(&p,NULL,NULL,NULL,3);
    av_assert0(!p && rc==AVERROR(ENOSYS));
    avpriv_slicethread_free(&p);
    printf("unavailable %d\n",rc);
#endif
    return 0;
}
