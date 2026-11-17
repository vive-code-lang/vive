/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stddef.h>
#include <stdio.h>
#include "libavutil/avassert.h"
#include "libavutil/thread.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"

static unsigned called, warnings, failure, ninit, destroyed_mutexes, destroyed_conds;
static int create_m(pthread_mutex_t *m, const pthread_mutexattr_t *a)
{
    if (++ninit==failure) return EAGAIN;
    return pthread_mutex_init(m,a);
}
static int create_c(pthread_cond_t *c, const pthread_condattr_t *a)
{
    if (++ninit==failure) return EAGAIN;
    return pthread_cond_init(c,a);
}
static int dispose_m(pthread_mutex_t *m) { destroyed_mutexes++; return pthread_mutex_destroy(m); }
static int dispose_c(pthread_cond_t *c) { destroyed_conds++; return pthread_cond_destroy(c); }
#define pthread_mutex_init create_m
#define pthread_cond_init create_c
#define pthread_mutex_destroy dispose_m
#define pthread_cond_destroy dispose_c
#define ff_frame_thread_init called_frame
#define ff_slice_thread_init called_slice
#define ff_frame_thread_free drop_frame
#define ff_slice_thread_free drop_slice
#include "libavcodec/pthread.c"

int called_frame(AVCodecContext *c) { called=1; return -43; }
int called_slice(AVCodecContext *c) { called=2; return -71; }
void drop_frame(AVCodecContext *c, int n) { av_assert0(n==c->thread_count); called=3; }
void drop_slice(AVCodecContext *c) { called=4; }
static void message(void *priv, int level, const char *format, va_list args)
{
    if (level == AV_LOG_WARNING) warnings++;
}

int main(void)
{
    const int counts[]={-1,0,1,2,17};
    av_log_set_callback(message);
    FFCodec codec={0};
    AVCodecContext c={.av_class=avcodec_get_class(), .codec=&codec.p};
    for (unsigned mask=0; mask<32; mask++) {
        codec.p.capabilities=((mask&1)?AV_CODEC_CAP_FRAME_THREADS:0)|((mask&2)?AV_CODEC_CAP_SLICE_THREADS:0);
        codec.caps_internal=(mask&4)?FF_CODEC_CAP_AUTO_THREADS:0;
        c.flags=(mask&8)?AV_CODEC_FLAG_LOW_DELAY:0;
        c.flags2=(mask&16)?AV_CODEC_FLAG2_CHUNKS:0;
        for (unsigned i=0;i<sizeof(counts)/sizeof(*counts);i++) {
            for (unsigned request=0;request<4;request++) {
                for (unsigned previous=0;previous<=3;previous+=3) {
                    c.thread_count=counts[i]; c.active_thread_type=previous; c.thread_type=request;
                    called=warnings=0;
                    int rc=ff_thread_init(&c); unsigned start=called;
                    ff_thread_free(&c);
                    printf("%u %d %u %u %d %u %u %d %d %u\n",mask,counts[i],request,previous,
                           rc,start,called,c.thread_count,c.active_thread_type,warnings);
                }
            }
        }
    }
    struct Locks { unsigned count; pthread_mutex_t m[2]; pthread_cond_t c[3]; };
    const unsigned offsets[]={offsetof(struct Locks,count),offsetof(struct Locks,m[0]),offsetof(struct Locks,m[1]),
                              THREAD_SENTINEL,offsetof(struct Locks,c[0]),offsetof(struct Locks,c[1]),
                              offsetof(struct Locks,c[2]),THREAD_SENTINEL};
    for (failure=0;failure<=5;failure++) {
        struct Locks locks={0};
        ninit=destroyed_mutexes=destroyed_conds=0;
        int rc=ff_pthread_init(&locks,offsets);unsigned finished=locks.count;
        ff_pthread_free(&locks,offsets);
        ff_pthread_free(&locks,offsets);
        av_assert0(locks.count==0);
        printf("objects %u %d %u %u %u\n",failure,rc,finished,destroyed_mutexes,destroyed_conds);
    }
    return 0;
}
