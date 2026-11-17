/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdio.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#define avpriv_slicethread_create graph_test_create
#define avpriv_slicethread_free graph_test_free
#include "libavfilter/pthread.c"
static int outcome, creates, frees;
static char handle;
int graph_test_create(AVSliceThread **slot,void *ctx,void (*job)(void *,int,int,int,int),
                      void (*main)(void *),int count)
{
    av_assert0(ctx && job && !main);
    creates++;
    *slot=outcome>0?(AVSliceThread *)(void *)&handle:NULL;
    return outcome;
}
void graph_test_free(AVSliceThread **slot){frees++;*slot=NULL;}
int main(void)
{
    const int replies[]={AVERROR(EAGAIN),0,1,2,7};
    for(int n=0;n<4;n++)for(unsigned i=0;i<5;i++) {
        FFFilterGraph g={0};
        g.p.nb_threads=n;
        g.p.thread_type=AVFILTER_THREAD_SLICE;
        outcome=replies[i];creates=frees=0;
        int rc=ff_graph_thread_init(&g);
        printf("init %d %d %d %d %d %d %d %d ",n,outcome,rc,g.p.nb_threads,g.p.thread_type,!!g.thread,!!g.thread_execute,creates);
        ff_graph_thread_free(&g);ff_graph_thread_free(&g);
        printf("%d %d\n",frees,!!g.thread);
    }
    FFFilterGraph g={0};g.p.nb_threads=4;g.p.thread_type=AVFILTER_THREAD_SLICE;
    av_max_alloc(1);int rc=ff_graph_thread_init(&g);av_max_alloc(SIZE_MAX);
    printf("allocation %d %d %d %d\n",rc,!!g.thread,g.p.nb_threads,g.p.thread_type);
    return 0;
}
