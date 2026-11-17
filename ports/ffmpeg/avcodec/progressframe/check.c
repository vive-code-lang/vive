/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <limits.h>
#include <stdatomic.h>
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/progressframe.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"
#include "libavutil/thread.h"

#if HAVE_THREADS
static pthread_mutex_t witness = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t change = PTHREAD_COND_INITIALIZER;
static int entries[2], exits[2];
static _Thread_local int waiter=-1;
static int watch_wait(pthread_cond_t *c,pthread_mutex_t *m)
{
    if (waiter >= 0) {
        pthread_mutex_lock(&witness);
        entries[waiter]++;
        pthread_cond_signal(&change);
        pthread_mutex_unlock(&witness);
    }
    return pthread_cond_wait(c,m);
}
#define pthread_cond_wait watch_wait
#endif
#include "libavcodec/threadprogress.c"
#if HAVE_THREADS
#undef pthread_cond_wait
typedef struct Wait { ThreadProgress *p; ProgressFrame *f; int i,n; } Wait;
static void *consume(void *opaque)
{
    Wait *w=opaque;waiter=w->i;
    if (w->p) ff_thread_progress_await(w->p,w->n);
    else ff_progress_frame_await(w->f,w->n);
    pthread_mutex_lock(&witness);
    exits[w->i]=1;
    pthread_cond_signal(&change);
    pthread_mutex_unlock(&witness);
    return NULL;
}
static void reached(const int *v,int a,int b)
{
    pthread_mutex_lock(&witness);
    while (v[0]<a || v[1]<b) pthread_cond_wait(&change,&witness);
    pthread_mutex_unlock(&witness);
}
static void report(ThreadProgress *p,ProgressFrame *f,int n)
{
    if (p) ff_thread_progress_report(p,n);
    else ff_progress_frame_report(f,n);
}
static void waits(ThreadProgress *p,ProgressFrame *producer,ProgressFrame *consumer)
{
    Wait w[]={{p,consumer,0,1},{p,consumer,1,9}};
    entries[0]=entries[1]=exits[0]=exits[1]=0;
    pthread_t t[2];
    for(int i=0;i<2;i++) av_assert0(!pthread_create(&t[i],NULL,consume,&w[i]));
    reached(entries,1,1);
    if (p) {
        ff_mutex_lock(&p->progress_mutex);ff_cond_broadcast(&p->progress_cond);ff_mutex_unlock(&p->progress_mutex);
    } else report(p,producer,0);
    reached(entries,2,2);
    report(p,producer,1);
    reached(exits,1,0);reached(entries,2,3);
    report(p,producer,-3);report(p,producer,8);
    reached(entries,2,4);
    report(p,producer,9);
    for(int i=0;i<2;i++)pthread_join(t[i],NULL);
    printf("waiters %d %d %d\n",!!p,exits[0],exits[1]);
}
#endif

static unsigned freed;
static int desired;
static void drop(void *opaque,uint8_t *data){freed++;av_free(data);}
static int fill_buffer(AVCodecContext *ctx,AVFrame *f,int flags)
{
    if(desired<0)return desired;
    int rc=av_frame_get_buffer(f,32);
    return rc<0?rc:desired;
}
static AVCodecContext *decoder(int threads)
{
    const AVCodec *codec=avcodec_find_decoder(AV_CODEC_ID_VP9);
    av_assert0(codec);
    AVCodecContext *c=avcodec_alloc_context3(codec);
    av_assert0(c);
    c->thread_type=FF_THREAD_FRAME;c->thread_count=threads;
    c->width=c->height=32;c->pix_fmt=AV_PIX_FMT_YUV420P;
    c->get_buffer2=fill_buffer;
    av_assert0(avcodec_open2(c,codec,NULL)==0);
    return c;
}
static void signals(void)
{
    int modes[]={0,1,7,-2};
    for(unsigned i=0;i<4;i++) {
        ThreadProgress p={0};
        int rc=ff_thread_progress_init(&p,modes[i]);
        av_assert0(!rc);
        printf("signal %d %u %d ",modes[i],p.init,atomic_load(&p.progress));
        ff_thread_progress_report(&p,4);ff_thread_progress_report(&p,2);
        ff_thread_progress_await(&p,4);
        printf("%d ",atomic_load(&p.progress));
        ff_thread_progress_reset(&p);
        printf("%d ",atomic_load(&p.progress));
        ff_thread_progress_destroy(&p);ff_thread_progress_reset(&p);
        printf("%u %d\n",p.init,atomic_load(&p.progress));
    }
#if HAVE_THREADS
    ThreadProgress p={0};
    av_assert0(!ff_thread_progress_init(&p,1));
    waits(&p,NULL,NULL);ff_thread_progress_destroy(&p);
#endif
}
static void custody(void)
{
    AVCodecContext *c=decoder(1);
    ProgressFrame a={0},b={0},blank={0};
    for(int stage=0;stage<2;stage++) {
        av_max_alloc(stage ? sizeof(AVFrame)-1 : 1);
        int rc=ff_progress_frame_alloc(c,&a);
        av_max_alloc(SIZE_MAX);
        printf("refused %d %d %d%d\n",stage,rc,!!a.f,!!a.progress);
        av_assert0(rc==AVERROR(ENOMEM));
    }
    av_assert0(!ff_progress_frame_alloc(c,&a));
    uintptr_t entry=(uintptr_t)a.progress;
    a.f->buf[0]=av_buffer_create(av_mallocz(8),8,drop,NULL,0);
    av_assert0(a.f->buf[0]);
    a.f->pts=294;
    ff_progress_frame_ref(&b,&a);
    printf("alias %d %d %lld %d\n",a.f==b.f,a.progress==b.progress,(long long)b.f->pts,av_refstruct_exclusive(b.progress));
    ff_progress_frame_replace(&a,&a);
    ff_progress_frame_replace(&a,&b);
    ff_progress_frame_unref(&b);
    printf("held %u %d %d\n",freed,!!a.f,av_refstruct_exclusive(a.progress));
    ff_progress_frame_replace(&a,&blank);
    printf("released %u %d%d\n",freed,!!a.f,!!a.progress);
    av_assert0(!ff_progress_frame_alloc(c,&a));
    printf("reset %d %d %d\n",entry==(uintptr_t)a.progress,!!a.f->buf[0],a.f->pts==AV_NOPTS_VALUE);
    ff_progress_frame_unref(&a);
    int codes[]={-47,0,3};
    for(unsigned i=0;i<3;i++){
        desired=codes[i];
        c->width=c->height=32;c->pix_fmt=AV_PIX_FMT_YUV420P;
        int rc=ff_progress_frame_get_buffer(c,&a,0);
        printf("buffer %d %d %d%d %d\n",desired,rc,!!a.f,!!a.progress,a.f?!!a.f->buf[0]:0);
        ff_progress_frame_unref(&a);
    }
    avcodec_free_context(&c);
#if HAVE_THREADS
    c=decoder(3);
    av_assert0(c->active_thread_type&FF_THREAD_FRAME);
    av_assert0(!ff_progress_frame_alloc(c,&a));
    ff_progress_frame_ref(&b,&a);
    waits(NULL,&a,&b);
    ff_progress_frame_unref(&a);ff_progress_frame_unref(&b);
    avcodec_free_context(&c);
#endif
}
int main(void){av_log_set_level(AV_LOG_QUIET);signals();custody();return 0;}
