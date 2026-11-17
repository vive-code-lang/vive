/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/executor.h"
#include "libavutil/mem.h"
#include "libavutil/thread.h"
#include "libavcodec/executor.h"

typedef struct Work {
    union { AVTask ordered; FFTask bucket; } node;
    int id, rank;
} Work;

typedef struct Batch {
    AVExecutor *ordered;
    FFExecutor *bucket;
    int ranked, recursive, gate, submit_from_ready;
    Work jobs[18];
    atomic_int hits[18];
    int order[32], count;
#if HAVE_THREADS
    pthread_mutex_t mutex;
    pthread_cond_t cond;
    int arrived, released, concurrent;
    void *locals[3];
#endif
} Batch;

static void submit(Batch *b, Work *j)
{
    if (b->ranked) ff_executor_execute(b->bucket,j ? &j->node.bucket : NULL);
    else av_executor_execute(b->ordered,j ? &j->node.ordered : NULL);
}
static int higher(const AVTask *old, const AVTask *next)
{
    return ((const Work *)old)->rank > ((const Work *)next)->rank;
}
static int ready(const AVTask *task, void *opaque)
{
    Batch *b=opaque;
    if (b->submit_from_ready && ((const Work *)task)->id==1) {
        b->submit_from_ready=0;
        submit(b,&b->jobs[14]);
    }
    return b->gate || ((const Work *)task)->id==0;
}
static int work(Batch *b,Work *j,void *local)
{
    av_assert0(local && atomic_fetch_add(&b->hits[j->id],1)==0);
    if (b->recursive && j->id==0) {
        for (int i=1; i<=10; i++) submit(b,&b->jobs[i]);
        b->gate=1;
    }
#if HAVE_THREADS
    if (b->concurrent) {
        pthread_mutex_lock(&b->mutex);
        if (b->arrived<3) {
            int i=b->arrived++;
            for (int p=0;p<i;p++) av_assert0(b->locals[p]!=local);
            b->locals[i]=local;
            pthread_cond_broadcast(&b->cond);
            while(!b->released) pthread_cond_wait(&b->cond,&b->mutex);
        }
        b->count++;
        pthread_cond_broadcast(&b->cond);
        pthread_mutex_unlock(&b->mutex);
        return -19;
    }
#endif
    b->order[b->count++]=j->id;
    return -19;
}
static int ordered_run(AVTask *task,void *local,void *opaque)
{
    av_assert0(!task->next);
    return work(opaque,(Work *)task,local);
}
static int bucket_run(FFTask *task,void *local,void *opaque)
{
    av_assert0(!task->next);
    return work(opaque,(Work *)task,local);
}
static void start(Batch *b,int count)
{
    for (int i=0;i<18;i++) {
        b->jobs[i].id=i;
        b->jobs[i].rank=(i*5+1)%7;
        b->jobs[i].node.bucket.priority=b->jobs[i].rank;
    }
    if (b->ranked) {
        FFTaskCallbacks cb={.user_data=b,.local_context_size=16,.priorities=3,.run=bucket_run};
        b->bucket=ff_executor_alloc(&cb,count);
        av_assert0(b->bucket);
    } else {
        AVTaskCallbacks cb={.user_data=b,.local_context_size=16,.priority_higher=higher,.ready=ready,.run=ordered_run};
        b->ordered=av_executor_alloc(&cb,count);
        av_assert0(b->ordered);
    }
}
static void finish(Batch *b)
{
    if (b->ranked) { ff_executor_free(&b->bucket); ff_executor_free(&b->bucket); av_assert0(!b->bucket); }
    else { av_executor_free(&b->ordered); av_executor_free(&b->ordered); av_assert0(!b->ordered); }
}
static void serial(int ranked,int threads)
{
    Batch b={.ranked=ranked,.recursive=1};start(&b,threads);
    submit(&b,&b.jobs[0]);
    av_assert0(b.count==11);
    printf("nested %d %d",ranked,threads);
    for (int i=0;i<b.count;i++) printf(" %d",b.order[i]);
    putchar('\n');finish(&b);
    if (!ranked) {
        Batch held={0};start(&held,threads);
        for (int i=1;i<6;i++) submit(&held,&held.jobs[i]);
        av_assert0(!held.count);
        held.gate=1;
        held.jobs[14].rank=9;
        held.submit_from_ready=1;
        submit(&held,NULL);
        printf("readiness %d",threads);
        for (int i=0;i<held.count;i++) printf(" %d",held.order[i]);
        putchar('\n');finish(&held);
    }
}
#if HAVE_THREADS
static void threaded(int ranked)
{
    Batch b={.ranked=ranked,.gate=1,.concurrent=1};
    pthread_mutex_init(&b.mutex,NULL);
    pthread_cond_init(&b.cond,NULL);
    start(&b,3);
    for (int i=0;i<18;i++) submit(&b,&b.jobs[i]);
    pthread_mutex_lock(&b.mutex);
    while(b.arrived<3) pthread_cond_wait(&b.cond,&b.mutex);
    b.released=1;pthread_cond_broadcast(&b.cond);
    while(b.count<18) pthread_cond_wait(&b.cond,&b.mutex);
    pthread_mutex_unlock(&b.mutex);
    finish(&b);
    for (int i=0;i<18;i++) av_assert0(atomic_load(&b.hits[i])==1);
    printf("concurrent %d %d %d\n",ranked,b.arrived,b.count);
    pthread_cond_destroy(&b.cond);pthread_mutex_destroy(&b.mutex);
}
#endif
static void rejected(void)
{
    Batch b={0};
    AVTaskCallbacks a={.user_data=&b,.local_context_size=8,.priority_higher=higher,.ready=ready,.run=ordered_run};
    FFTaskCallbacks f={.user_data=&b,.local_context_size=8,.priorities=3,.run=bucket_run};
    av_assert0(!av_executor_alloc(NULL,2) && !ff_executor_alloc(NULL,2));
    for (int i=0;i<4;i++) {
        AVTaskCallbacks v=a;
        if(i==0) v.user_data=NULL;
        if(i==1) v.run=NULL;
        if(i==2) v.ready=NULL;
        if(i==3) v.priority_higher=NULL;
        av_assert0(!av_executor_alloc(&v,2));
    }
    for (int i=0;i<3;i++) {
        FFTaskCallbacks v=f;
        if(i==0) v.user_data=NULL;
        if(i==1) v.run=NULL;
        if(i==2) v.priorities=0;
        av_assert0(!ff_executor_alloc(&v,2));
    }
    av_max_alloc(1);
    av_assert0(!av_executor_alloc(&a,3) && !ff_executor_alloc(&f,3));
    av_max_alloc(SIZE_MAX);
    av_executor_free(NULL);ff_executor_free(NULL);
    puts("callback and allocation refusals");
}

int main(void)
{
    rejected();
    for(int ranked=0;ranked<2;ranked++) {
        serial(ranked,0);
#if HAVE_THREADS
        threaded(ranked);
#else
        serial(ranked,3);
#endif
    }
    return 0;
}
