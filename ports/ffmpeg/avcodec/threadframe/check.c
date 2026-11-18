/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Compile this driver separately against each registered source tree. The
 * condition observer calls pthreads itself, including for spurious wakeups. */
#include "config.h"
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/internal.h"
#include "libavcodec/thread.h"
#include "libavcodec/threadframe.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

static int buffer_result, buffer_calls, late_logs, fail_logs, setup_logs, progress_logs, next_flags;
#if HAVE_THREADS
#include "libavutil/thread.h"
static pthread_mutex_t witness_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t witness_cond = PTHREAD_COND_INITIALIZER;
static _Thread_local int waiter = -1;
static int entries[3], exits[3], reports, locked_calls;
static pthread_mutex_t *pool_mutex;

static int observe_wait(pthread_cond_t *cond, pthread_mutex_t *mutex)
{
    if (waiter >= 0) {
        pthread_mutex_lock(&witness_mutex);
        entries[waiter]++;
        pthread_cond_signal(&witness_cond);
        pthread_mutex_unlock(&witness_mutex);
    }
    return pthread_cond_wait(cond, mutex);
}
static int observe_broadcast(pthread_cond_t *cond)
{
    reports++;
    return pthread_cond_broadcast(cond);
}
#define pthread_cond_wait observe_wait
#define pthread_cond_broadcast observe_broadcast
#if CONFIG_LIBVIVE_THREADFRAME && CONFIG_LIBVIVE_PROGRESSFRAME
#include "libavcodec/threadprogress.c"
#endif
#include "libavcodec/pthread_frame.c"
#undef pthread_cond_wait
#undef pthread_cond_broadcast
#endif

int tf_test_buffer(AVCodecContext *ctx, AVFrame *f, int flags)
{
    av_assert0(ctx && f && flags == next_flags);
    buffer_calls++;
#if HAVE_THREADS
    if (pool_mutex) {
        int ret = pthread_mutex_trylock(pool_mutex);
        if (ret) {
            av_assert0(ret == EBUSY);
            locked_calls++;
        } else {
            pthread_mutex_unlock(pool_mutex);
        }
    }
#endif
    return buffer_result;
}
static void observe_log(void *ctx, int level, const char *fmt, va_list ap)
{
    char msg[160];
    vsnprintf(msg, sizeof(msg), fmt, ap);
    if (!strcmp(msg, "get_buffer() cannot be called after ff_thread_finish_setup()\n")) late_logs++;
    else if (!strcmp(msg, "thread_get_buffer() failed\n")) fail_logs++;
    else if (!strcmp(msg, "Multiple ff_thread_finish_setup() calls\n")) setup_logs++;
    else if (strstr(msg," finished ") || strstr(msg,"thread awaiting ")) progress_logs++;
}

static void transfers(void)
{
    AVCodecContext owners[2] = {0};
    for (int mode = 0; mode < 2; mode++) {
        for (int has = 0; has < 2; has++) {
            for (int fail = 0; fail < 2; fail++) {
                ThreadFrame src = {.f = av_frame_alloc(), .owner = {owners, owners + 1}};
                ThreadFrame dst = {.f = av_frame_alloc(), .owner = {owners + 1, owners}};
                av_assert0(src.f && dst.f);
                src.f->format = AV_PIX_FMT_GRAY8;
                src.f->width = src.f->height = 7;
                av_assert0(av_frame_get_buffer(src.f, 0) == 0);
                src.f->data[0][0] = 73;
                if (has) src.progress = av_refstruct_allocz(16);
                if (mode) dst.progress = av_refstruct_allocz(16);
                if (fail) av_max_alloc(1);
                int rc = mode ? ff_thread_replace_frame(&dst, &src) : ff_thread_ref_frame(&dst, &src);
                av_max_alloc(SIZE_MAX);
                printf("ref %d%d%d %d %d%d%d%d %d %d\n", mode, has, fail, rc,
                       dst.owner[0] == owners, dst.owner[1] == owners + 1, !!dst.progress, dst.progress == src.progress,
                       dst.f->data[0] ? dst.f->data[0][0] : -1, av_buffer_get_ref_count(src.f->buf[0]));
                /* No-thread release deliberately leaves progress alone. */
                ff_thread_release_ext_buffer(&dst);
                printf("drop %d%d%d %d\n", !!dst.owner[0], !!dst.owner[1], !!dst.progress,
                       src.progress ? av_refstruct_exclusive(src.progress) : 0);
                av_refstruct_unref(&src.progress);
                av_refstruct_unref(&dst.progress);
                av_frame_free(&src.f);
                av_frame_free(&dst.f);
            }
        }
    }
    ThreadFrame absent = {0};
    ff_thread_release_ext_buffer(&absent);
}

#if HAVE_THREADS
static int context_update(AVCodecContext *a, const AVCodecContext *b) { return 0; }

static void buffers(AVCodecContext *ctx, FFCodec *codec, PerThreadContext *p)
{
    AVFrame *f = av_frame_alloc();
    for (int active = 0; active < 2; active++) {
        ctx->active_thread_type = active ? FF_THREAD_FRAME : 0;
        for (int hook = 0; hook < 2; hook++) {
            codec->update_thread_context = hook ? context_update : NULL;
            for (int state = STATE_INPUT_READY; state <= STATE_SETUP_FINISHED; state++) {
                atomic_store(&p->state, state);
                for (int ext = 0; ext < 2; ext++) {
                    for (int result = -1; result < 2; result++) {
                        ThreadFrame picture = {.f = f};
                        buffer_result = result * AVERROR(EINVAL);
                        next_flags = 0x238;
                        buffer_calls = locked_calls = late_logs = fail_logs = 0;
                        int rc = ext ? ff_thread_get_ext_buffer(ctx, &picture, next_flags) :
                                       ff_thread_get_buffer(ctx, f, next_flags);
                        printf("buf %d%d%d%d %d %d %d %d%d%d%d %d%d%d %d\n", active,hook,state,ext,
                               buffer_result,rc,ff_thread_can_start_frame(ctx),buffer_calls,locked_calls,late_logs,
                               fail_logs,picture.owner[0] == ctx,picture.owner[1] == ctx,!!picture.progress,
                               picture.progress ? atomic_load(&picture.progress->progress[1]) : 0);
                        ff_thread_release_ext_buffer(&picture);
                    }
                }
            }
        }
    }
    ctx->active_thread_type = FF_THREAD_FRAME;
    ThreadFrame empty = {.f = f};
    buffer_calls = 0;
    av_max_alloc(1);
    int rc = ff_thread_get_ext_buffer(ctx, &empty, 7);
    av_max_alloc(SIZE_MAX);
    printf("alloc %d %d%d%d %d\n", rc,empty.owner[0] == ctx,empty.owner[1] == ctx,!!empty.progress,buffer_calls);
    av_frame_free(&f);
}

static void setup(AVCodecContext *ctx, PerThreadContext *p)
{
    FrameThreadContext *parent = p->parent;
    FFHWAccel hw = {0};
    for (int mode = -1; mode < 4; mode++) {
        for (int pre = 0; pre < 2; pre++) {
            ctx->hwaccel = mode == -1 ? NULL : &hw.p;
            hw.caps_internal = mode;
            ctx->hwaccel_context = &hw;
            ctx->internal->hwaccel_priv_data = p;
            p->hwaccel_serializing = pre;
            p->hwaccel_threadsafe = 9;
            p->async_serializing = 0;
            parent->stash_hwaccel = NULL;
            parent->stash_hwaccel_context = NULL;
            parent->stash_hwaccel_priv = NULL;
            if (pre) pthread_mutex_lock(&parent->hwaccel_mutex);
            atomic_store(&p->state, STATE_SETTING_UP);
            reports = 0;
            ff_thread_finish_setup(ctx);
            int mutex_busy = pthread_mutex_trylock(&parent->hwaccel_mutex);
            if (!mutex_busy) pthread_mutex_unlock(&parent->hwaccel_mutex);
            printf("setup %d %d %d%d%d %d%d%d %d %d %d %d\n", mode,pre,p->hwaccel_serializing,
                   p->hwaccel_threadsafe,p->async_serializing,parent->stash_hwaccel == &hw.p,
                   parent->stash_hwaccel_context == &hw,parent->stash_hwaccel_priv == p,
                   mutex_busy == EBUSY,parent->async_lock,atomic_load(&p->state),reports);
            if (p->hwaccel_serializing) pthread_mutex_unlock(&parent->hwaccel_mutex);
            parent->async_lock = 0;
        }
    }
    ctx->hwaccel = NULL;
    parent->stash_hwaccel = NULL;
    atomic_store(&p->state, STATE_SETUP_FINISHED);
    ff_thread_finish_setup(ctx);
    printf("repeat %d\n",setup_logs);
    ctx->active_thread_type = 0;
    atomic_store(&p->state, STATE_INPUT_READY);
    ff_thread_finish_setup(ctx);
    printf("inactive %d\n", atomic_load(&p->state));
}

typedef struct Watch { ThreadFrame *f; int index, field, target; } Watch;

static void *consume(void *arg)
{
    Watch *w = arg;
    waiter = w->index;
    ff_thread_await_progress(w->f, w->target, w->field);
    pthread_mutex_lock(&witness_mutex);
    exits[waiter] = 1;
    pthread_cond_signal(&witness_cond);
    pthread_mutex_unlock(&witness_mutex);
    return NULL;
}
static void reached(const int value[3], int a, int b, int c)
{
    pthread_mutex_lock(&witness_mutex);
    while (value[0] < a || value[1] < b || value[2] < c)
        pthread_cond_wait(&witness_cond, &witness_mutex);
    pthread_mutex_unlock(&witness_mutex);
}
static void synchronization(AVCodecContext *ctx, PerThreadContext *p)
{
    ThreadFrame empty = {0};
    ff_thread_report_progress(&empty, INT_MAX, 1);
    ff_thread_await_progress(&empty, INT_MAX, 0);
    ThreadFrameProgress progress;
    atomic_init(&progress.progress[0], -1);
    atomic_init(&progress.progress[1], -1);
    ThreadFrame frame = {.owner = {ctx,ctx}, .progress = &progress};
    ff_thread_await_progress(&frame, INT_MIN, 0);
    ff_thread_report_progress(&frame, -2, 1);
    Watch waits[] = {{&frame,0,0,0},{&frame,1,0,5},{&frame,2,1,10}};
    pthread_t group[3];
    for (int i = 0; i < 3; i++) av_assert0(!pthread_create(&group[i], NULL, consume, &waits[i]));
    reached(entries,1,1,1);
    pthread_mutex_lock(&p->progress_mutex);
    pthread_cond_broadcast(&p->progress_cond);
    pthread_mutex_unlock(&p->progress_mutex);
    reached(entries,2,2,2);
    reports = 0;
    ff_thread_report_progress(&frame, 0, 0);
    reached(exits,1,0,0);
    reached(entries,2,3,3);
    ff_thread_report_progress(&frame, 0, 0);
    ff_thread_report_progress(&frame, -2, 0);
    ff_thread_report_progress(&frame, 4, 1);
    reached(entries,2,4,4);
    ff_thread_report_progress(&frame, 5, 0);
    reached(exits,1,1,0);
    reached(entries,2,4,5);
    ff_thread_report_progress(&frame, 10, 1);
    for (int i = 0; i < 3; i++) pthread_join(group[i],NULL);
    atomic_store(&p->debug_threads, 1);
    ff_thread_report_progress(&frame, INT_MAX, 1);
    ff_thread_await_progress(&frame, INT_MAX, 1);
    printf("wait %d%d%d %d %d %d %d\n", exits[0],exits[1],exits[2],reports,
           atomic_load(&progress.progress[0]), atomic_load(&progress.progress[1]), progress_logs);
}
#endif

int main(void)
{
    av_log_set_callback(observe_log);
    av_log_set_level(AV_LOG_DEBUG);
    transfers();
#if HAVE_THREADS
    FFCodec codec = {0};
    FrameThreadContext parent = {0};
    PerThreadContext worker = {.parent = &parent};
    AVCodecInternal internal = {.thread_ctx = &worker};
    AVCodecContext ctx = {.av_class = avcodec_get_class(), .internal = &internal, .codec = &codec.p};
    pthread_mutex_init(&parent.buffer_mutex,NULL);
    pthread_mutex_init(&parent.async_mutex,NULL);
    pthread_mutex_init(&parent.hwaccel_mutex,NULL);
    pthread_cond_init(&parent.async_cond,NULL);
    pthread_mutex_init(&worker.progress_mutex,NULL);
    pthread_cond_init(&worker.progress_cond,NULL);
    pool_mutex = &parent.buffer_mutex;
    atomic_init(&worker.debug_threads, 0);
    atomic_init(&worker.state, STATE_SETTING_UP);
    buffers(&ctx,&codec,&worker);
    setup(&ctx,&worker);
    synchronization(&ctx,&worker);
    pthread_cond_destroy(&worker.progress_cond);
    pthread_mutex_destroy(&worker.progress_mutex);
    pthread_cond_destroy(&parent.async_cond);
    pthread_mutex_destroy(&parent.buffer_mutex);
    pthread_mutex_destroy(&parent.async_mutex);
    pthread_mutex_destroy(&parent.hwaccel_mutex);
#else
    AVCodecContext ctx = {0};
    ThreadFrame frame = {.f = av_frame_alloc()};
    for (int r = -1; r < 2; r++) {
        buffer_result = r;
        printf("plain %d %d ", ff_thread_get_buffer(&ctx,frame.f,0), ff_thread_get_ext_buffer(&ctx,&frame,0));
        printf("%d%d %d\n",frame.owner[0] == &ctx,frame.owner[1] == &ctx,ff_thread_can_start_frame(&ctx));
        ff_thread_release_ext_buffer(&frame);
    }
    av_frame_free(&frame.f);
#endif
    return 0;
}
