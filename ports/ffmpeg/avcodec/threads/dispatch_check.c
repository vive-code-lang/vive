/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdatomic.h>
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavcodec/internal.h"
#include "libavcodec/thread.h"
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#if HAVE_THREADS
#include "libavcodec/pthread_internal.h"
#endif

typedef struct Job { int value; long pad; } Job;
typedef struct Call { atomic_int runs, main; } Call;
static int strided(AVCodecContext *ctx, void *job)
{
    Call *c=ctx->opaque;
    atomic_fetch_add(&c->runs,1);
    return job ? ((Job *)job)->value*7-29 : -47;
}
static int indexed(AVCodecContext *ctx, void *arg, int job, int lane)
{
    av_assert0(lane>=0 && lane<ctx->thread_count);
    return strided(ctx, &((Job *)arg)[job]);
}
static int main_action(AVCodecContext *ctx)
{
    Call *c=ctx->opaque;
    atomic_fetch_add(&c->main,1);
    return 77;
}
static void show(int mode,int n,Call *c,const int *results)
{
    printf("call %d %d %d %d",mode,n,atomic_exchange(&c->runs,0),atomic_exchange(&c->main,0));
    if (results) for (int i=0;i<n;i++) printf(" %d",results[i]);
    putchar('\n');
}
static void dispatch(int requested,int height,int with_main)
{
    FFCodec codec={0};
    AVCodecInternal internal={0};
    Call rec={0};
    AVCodecContext c={.codec=&codec.p,.opaque=&rec,.internal=&internal,.height=height,.thread_count=requested,
                      .active_thread_type=FF_THREAD_SLICE,.execute=avcodec_default_execute,.execute2=avcodec_default_execute2};
    int threaded=0;
#if HAVE_THREADS
    codec.caps_internal=with_main?FF_CODEC_CAP_SLICE_THREAD_HAS_MF:0;
    av_assert0(ff_slice_thread_init(&c)==0);
    threaded=!!(c.active_thread_type&FF_THREAD_SLICE);
#else
    c.thread_count=1;c.active_thread_type=0;
#endif
    printf("init %d %d %d %d %d\n",requested,height,with_main,c.thread_count,threaded);
    Job jobs[11];int results[11];
    for (int i=0;i<11;i++) jobs[i].value=i+11;
    av_assert0(c.execute(&c,strided,&jobs[10],results,11,-(int)sizeof(Job))==0);
    show(0,11,&rec,results);
    av_assert0(c.execute(&c,strided,NULL,NULL,3,0)==0);
    show(1,3,&rec,NULL);
    av_assert0(c.execute2(&c,indexed,jobs,results,0)==0);
    show(2,0,&rec,results);
#if HAVE_THREADS
    if (threaded) {
        av_assert0(ff_slice_thread_execute_with_mainfunc(&c,indexed,main_action,jobs,results,11)==0);
        show(3,11,&rec,results);
    }
#endif
    av_assert0(c.execute2(&c,indexed,jobs,results,7)==0);
    show(4,7,&rec,results);
    av_assert0(c.execute(&c,strided,jobs,results,5,sizeof(Job))==0);
    show(5,5,&rec,results);
#if HAVE_THREADS
    if (threaded) {
        ff_slice_thread_execute_with_mainfunc(&c,indexed,NULL,jobs,NULL,3);
        show(6,3,&rec,NULL);
        ff_slice_thread_free(&c);
        av_assert0(!c.internal->thread_ctx);
    }
#endif
}
int main(void)
{
    av_cpu_force_count(5);
    for (int main=0;main<=1;main++) {
        dispatch(0,0,main);
        dispatch(0,16,main);
        dispatch(0,17,main);
        dispatch(1,33,main);
        dispatch(4,8,main);
    }
    return 0;
}
