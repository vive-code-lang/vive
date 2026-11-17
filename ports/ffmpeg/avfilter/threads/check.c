/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdatomic.h>
#include <stdio.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/avfilter_internal.h"
#include "libavfilter/filters.h"
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"

typedef struct Jobs { atomic_int hits[13]; } Jobs;
static int first_calls, late_calls;

static int action(AVFilterContext *ctx, void *arg, int i, int count)
{
    Jobs *j=arg;
    av_assert0(i>=0 && i<count && count<=13);
    av_assert0(atomic_fetch_add(&j->hits[i],1)==0);
    return count-9*i;
}

static int custom(AVFilterContext *ctx,avfilter_action_func *f,void *arg,int *r,int n)
{
    first_calls++;
    for (int i=n-1;i>=0;i--) {
        int v=f(ctx,arg,i,n);
        if (r) r[i]=v;
    }
    return -47;
}
static int later(AVFilterContext *ctx,avfilter_action_func *f,void *arg,int *r,int n)
{
    late_calls++;
    return custom(ctx,f,arg,r,n);
}

static void dispatch(AVFilterContext *c,int n,int capture)
{
    int results[13]={0};
    Jobs jobs={0};
    int rc=ff_filter_execute(c,action,&jobs,capture?results:NULL,n);
    printf("jobs %d %d %d %d %d",n,capture,rc,first_calls,late_calls);
    for(int i=0;i<n;i++) {
        av_assert0(atomic_load(&jobs.hits[i])==1);
        if(capture) printf(" %d",results[i]);
    }
    putchar('\n');
}

static void graph(int threads,int type,int supplied)
{
    AVFilterGraph *g=avfilter_graph_alloc();
    av_assert0(g);
    g->nb_threads=threads;g->thread_type=type;
    if (supplied) g->execute=custom;
    first_calls=late_calls=0;
    for (int i=0;i<3;i++) {
        const char *kind=i==1?"null":"hflip";
        AVFilterContext *c=avfilter_graph_alloc_filter(g,avfilter_get_by_name(kind),kind);
        av_assert0(c && avfilter_init_str(c,NULL)>=0);
        printf("graph %d %d %d %d %d %d %d",threads,type,supplied,i,g->nb_threads,g->thread_type,c->thread_type);
        int limits[]={-1,0,1,9};
        for (unsigned j=0;j<4;j++){c->nb_threads=limits[j];printf(" %d",ff_filter_get_nb_threads(c));}
        putchar('\n');
        dispatch(c,13,1);dispatch(c,3,0);dispatch(c,0,1);dispatch(c,-1,1);
        if (i==0) g->execute=later;
    }
    avfilter_graph_free(&g);
    av_assert0(!g);
}

int main(void)
{
    av_cpu_force_count(3);
    int counts[]={0,1,4};
    for(unsigned i=0;i<3;i++)
        for(int enabled=0;enabled<2;enabled++)
            for(int supplied=0;supplied<2;supplied++)
                graph(counts[i],enabled?AVFILTER_THREAD_SLICE:0,supplied);
    return 0;
}
