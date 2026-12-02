/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef HAVE_AV_CONFIG_H
#define HAVE_AV_CONFIG_H 1
#endif
#include "config.h"
#include "libavutil/internal.h"
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavutil/thread.h"

static pthread_mutex_t control=PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t change=PTHREAD_COND_INITIALIZER;
static int started[33],allow[33],waiting,fail_on,attempts,created,joined;
static _Thread_local int enqueue_thread;
static int et_wait(pthread_cond_t *c,pthread_mutex_t *m)
{
    if(enqueue_thread) {
        pthread_mutex_lock(&control);waiting++;pthread_cond_broadcast(&change);pthread_mutex_unlock(&control);
    }
    return pthread_cond_wait(c,m);
}
static int et_create(pthread_t *t,const pthread_attr_t *a,void *(*entry)(void *),void *v)
{
    if (++attempts==fail_on)return EAGAIN;
    int rc=pthread_create(t,a,entry,v);if(!rc)created++;
    return rc;
}
static int refuse_join;
static int et_join(pthread_t t, void **ret)
{
    if (refuse_join && joined == 1) return EINVAL;
    int rc = pthread_join(t,ret);
    if (!rc) ++joined;
    return rc;
}
#define pthread_cond_wait et_wait
#define pthread_create et_create
#define pthread_join et_join
#define ff_encode_encode_cb et_encode
#include "libavcodec/frame_thread_encoder.c"
#undef pthread_cond_wait
#undef pthread_create
#undef pthread_join
#undef ff_encode_encode_cb

static AVCodecContext *parent;
int et_encode(AVCodecContext *ctx, AVPacket *pkt, AVFrame *frame, int *got)
{
    int id = frame->pts;
    av_assert0(ctx!=parent && ctx->opaque==parent && ctx->thread_count==1 && !(ctx->active_thread_type&FF_THREAD_FRAME));
    av_assert0(ctx->width==parent->width && ctx->get_encode_buffer==parent->get_encode_buffer);
    av_assert0(ctx->intra_matrix!=parent->intra_matrix && ctx->intra_matrix[0]==parent->intra_matrix[0]);
    av_assert0(ctx->chroma_intra_matrix!=parent->chroma_intra_matrix && ctx->chroma_intra_matrix[63]==parent->chroma_intra_matrix[63]);
    av_assert0(ctx->inter_matrix!=parent->inter_matrix && ctx->inter_matrix[19]==parent->inter_matrix[19]);
    pthread_mutex_lock(&control);
    started[id]=1;pthread_cond_broadcast(&change);
    while (!allow[id]) pthread_cond_wait(&change,&control);
    pthread_mutex_unlock(&control);
    av_frame_unref(frame);
    *got=0;
    if (id%7==3)return AVERROR_INVALIDDATA;
    if (id%5==1)return 0;
    av_assert0(!av_new_packet(pkt,2));pkt->data[0]=id;pkt->data[1]=id+4;pkt->pts=100+id;
    *got=1;
    return 0;
}

static AVCodecContext *context(int n)
{
    const AVCodec *codec=avcodec_find_encoder(AV_CODEC_ID_MJPEG);
    AVCodecContext *c=avcodec_alloc_context3(codec);
    av_assert0(codec && c);
    c->opaque=c;c->width=c->height=32;c->pix_fmt=AV_PIX_FMT_YUVJ420P;
    c->thread_count=n;c->thread_type=FF_THREAD_FRAME;c->flags|=AV_CODEC_FLAG_QSCALE;
    c->time_base=(AVRational){1,25};c->global_quality=4*FF_QP2LAMBDA;
    c->intra_matrix=av_malloc_array(64,sizeof(*c->intra_matrix));
    c->chroma_intra_matrix=av_malloc_array(64,sizeof(*c->chroma_intra_matrix));
    c->inter_matrix=av_malloc_array(64,sizeof(*c->inter_matrix));
    av_assert0(c->intra_matrix && c->chroma_intra_matrix && c->inter_matrix);
    for(int i=0;i<64;i++){c->intra_matrix[i]=10+i/8;c->chroma_intra_matrix[i]=12+i/8;c->inter_matrix[i]=15+i/8;}
    return c;
}
static AVFrame *input(int id)
{
    AVFrame *f=av_frame_alloc();
    av_assert0(f);f->width=f->height=32;f->format=AV_PIX_FMT_YUVJ420P;f->pts=id;
    av_assert0(av_frame_get_buffer(f,32)==0);return f;
}
typedef struct Call { AVCodecContext *c; AVFrame *f; AVPacket *p; int got,rc,advanced; } Call;
static void *submit(void *arg)
{
    Call *q=arg;ThreadContext *pool=q->c->internal->frame_thread_encoder;
    unsigned old=pool->finished_task_index;
    q->rc=ff_thread_video_encode_frame(q->c,q->p,q->f,&q->got);
    q->advanced=pool->finished_task_index!=old;
    if(q->f)av_assert0(!q->f->buf[0] && q->f->pts==AV_NOPTS_VALUE);
    return NULL;
}
static void *blocking_submit(void *arg){enqueue_thread=1;return submit(arg);}
static void observe(Call *q,int *received)
{
    if(q->advanced) {
        int id=(*received)++;
        int expected=(id%7==3)?AVERROR_INVALIDDATA:0;
        int payload=!expected && id%5!=1;
        av_assert0(q->rc==expected && !!q->got==payload && !!q->p->size==payload);
        if(payload)av_assert0(q->p->data[0]==id && q->p->pts==100+id);
        printf("out %d %d %d %d\n",id,q->rc,q->got,q->p->size);
    } else av_assert0(!q->rc && !q->got && !q->p->size);
    av_frame_free(&q->f);av_packet_free(&q->p);
}
static void run(int n)
{
    memset(started,0,sizeof(started));memset(allow,0,sizeof(allow));waiting=attempts=created=joined=fail_on=0;
    parent=context(n);av_assert0(!avcodec_open2(parent,parent->codec,NULL) && (parent->active_thread_type&FF_THREAD_FRAME));
    ThreadContext *pool=parent->internal->frame_thread_encoder;int received=0;
    Call empty={parent,NULL,av_packet_alloc()};submit(&empty);av_assert0(!empty.advanced);observe(&empty,&received);
    for(int i=0;i<n;i++){
        Call q={parent,input(i),av_packet_alloc()};
        submit(&q);av_assert0(!q.advanced);observe(&q,&received);
    }
    pthread_mutex_lock(&control);
    for(int i=0;i<n;i++)while(!started[i])pthread_cond_wait(&change,&control);
    allow[n-1]=1;pthread_cond_broadcast(&change);pthread_mutex_unlock(&control);
    pthread_mutex_lock(&pool->finished_task_mutex);
    while(!pool->tasks[n-1].finished)pthread_cond_wait(&pool->finished_task_cond,&pool->finished_task_mutex);
    pthread_mutex_unlock(&pool->finished_task_mutex);
    Call delayed={parent,input(n),av_packet_alloc()};pthread_t blocked;
    av_assert0(!pthread_create(&blocked,NULL,blocking_submit,&delayed));
    pthread_mutex_lock(&control);while(!waiting)pthread_cond_wait(&change,&control);
    for(int i=0;i<33;i++)allow[i]=1;
    pthread_cond_broadcast(&change);pthread_mutex_unlock(&control);
    pthread_join(blocked,NULL);av_assert0(delayed.advanced);observe(&delayed,&received);
    for(int i=n+1;i<33;i++){Call q={parent,input(i),av_packet_alloc()};submit(&q);observe(&q,&received);}
    while(received<33){Call q={parent,NULL,av_packet_alloc()};submit(&q);av_assert0(q.advanced);observe(&q,&received);}
    Call last={parent,NULL,av_packet_alloc()};submit(&last);av_assert0(!last.advanced);observe(&last,&received);
    printf("ring %d %u %u %u\n",n,pool->next_task_index,pool->task_index,pool->finished_task_index);
#if defined(CONFIG_LIBVIVE_ENCODER_THREADS) && CONFIG_LIBVIVE_ENCODER_THREADS
    refuse_join = 1;
    av_assert0(!vive_encoder_pool_free((uintptr_t)parent));
    av_assert0(joined == 1 && parent->internal->frame_thread_encoder == pool);
    av_assert0(pool->tasks[0].indata && pool->tasks[0].outdata);
    refuse_join = 0;
#endif
    avcodec_free_context(&parent);av_assert0(created==n && joined==n);
}
int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for(fail_on=1;fail_on<=4;fail_on++){
        parent=context(4);attempts=created=joined=0;
        int rc=avcodec_open2(parent,parent->codec,NULL);avcodec_free_context(&parent);
        av_assert0(rc==AVERROR(EAGAIN) && created==joined);
        printf("partial %d %d %d %d\n",fail_on,rc,created,joined);
    }
    run(2);run(4);
    return 0;
}
