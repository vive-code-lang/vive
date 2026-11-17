/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/thread.h"
#include "libavcodec/vvc/refs.h"

/* Refuse individual resources while the registered lifecycle runs normally.
 * Only allocations in this translation unit use these hooks. */
static int allocation, fail_at, locks, conditions;
static pthread_mutex_t observation_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t observation_cond = PTHREAD_COND_INITIALIZER;
static int wait_count, finished;
static void observe_finish(VVCFrame *frame) { ++finished; }
static int observe_wait(AVCond *c, AVMutex *m)
{
    pthread_mutex_lock(&observation_lock);
    ++wait_count;
    pthread_cond_signal(&observation_cond);
    pthread_mutex_unlock(&observation_lock);
    return ff_cond_wait(c, m);
}
static void *probe_calloc(size_t n, size_t size)
{
    return ++allocation == fail_at ? NULL : av_calloc(n, size);
}
static void *probe_malloc(size_t size)
{
    return ++allocation == fail_at ? NULL : av_malloc(size);
}
static int init_lock(AVMutex *m)
{
    int rc = ++allocation == fail_at ? EINVAL : ff_mutex_init(m, NULL);
    locks += !rc;
    return rc;
}
static int init_cond(AVCond *c)
{
    int rc = ++allocation == fail_at ? EINVAL : ff_cond_init(c, NULL);
    conditions += !rc;
    return rc;
}
static void destroy_lock(AVMutex *m) { --locks; ff_mutex_destroy(m); }
static void destroy_cond(AVCond *c) { --conditions; ff_cond_destroy(c); }
#define av_calloc probe_calloc
#define av_malloc probe_malloc
#undef ff_mutex_init
#undef ff_cond_init
#undef ff_mutex_destroy
#undef ff_cond_destroy
#undef ff_cond_wait
#define ff_mutex_init(m, attr) init_lock(m)
#define ff_cond_init(c, attr) init_cond(c)
#define ff_mutex_destroy(m) destroy_lock(m)
#define ff_cond_destroy(c) destroy_cond(c)
#define ff_cond_wait(c, m) observe_wait(c, m)
#define ff_vvc_report_frame_finished observe_finish
#include "libavcodec/vvc/thread.c"

typedef struct Wait {
    VVCFrameContext *frame;
    VVCContext *decoder;
    int status;
} Wait;

static void *drain(void *opaque)
{
    Wait *w = opaque;
    w->status = ff_vvc_frame_wait(w->decoder, w->frame);
    return NULL;
}

static void clear_after_wait(VVCFrameThread *ft, atomic_int *pending, int n)
{
    pthread_mutex_lock(&observation_lock);
    while (wait_count < n)
        pthread_cond_wait(&observation_cond, &observation_lock);
    pthread_mutex_unlock(&observation_lock);
    ff_mutex_lock(&ft->lock);
    atomic_store(pending, 0);
    ff_cond_signal(&ft->cond);
    ff_mutex_unlock(&ft->lock);
}

static void shape(VVCPPS *pps, int width, int height)
{
    pps->ctb_width = width;
    pps->ctb_height = height;
    pps->ctb_count = width * height;
}

static void grid(const VVCFrameThread *ft)
{
    printf("grid %d %d %d %d status=%d\n", ft->ctu_width, ft->ctu_height, ft->ctu_count,
           ft->ctu_size, atomic_load(&ft->ret));
    for (int i = 0; i < ft->ctu_count; i++) {
        const VVCTask *t = &ft->tasks[i];
        printf("%d %d %d %d %u", t->rx, t->ry, t->rs, t->stage, atomic_load(&t->target_inter_score));
        for (int j = 0; j < VVC_TASK_STAGE_LAST; j++)
            printf(" %u", atomic_load(&t->score[j]));
        putchar('\n');
    }
    for (int i = 0; i < VVC_PROGRESS_LAST; i++) {
        printf("row %d", ft->row_progress[i]);
        for (int j = 0; j < ft->ctu_height; j++)
            printf(" %d", atomic_load(&ft->rows[j].col_progress[i]));
        putchar('\n');
    }
}

int main(int argc, char **argv)
{
    H266RawSPS *raw = calloc(1, sizeof(*raw));
    VVCFrameContext *fc = calloc(1, sizeof(*fc));
    uint16_t boundaries[4] = {0, 0, 0, 0};
    int16_t slice_ids[8] = {0};
    VVCSPS sps = {.r = raw, .ctb_size_y = 64, .ctb_log2_size_y = 6};
    VVCPPS pps = {.ctb_to_row_bd = boundaries, .ctb_to_col_bd = boundaries};
    fc->ps.sps = &sps;
    fc->ps.pps = &pps;
    fc->tab.slice_idx = slice_ids;
    if (argc != 2)
        return 1;
    shape(&pps, 2, 1);
    if (ff_vvc_frame_thread_init(fc) < 0)
        return 2;
    if (!strcmp(argv[1], "double-free")) {
        ff_vvc_frame_thread_free(fc);
        ff_vvc_frame_thread_free(fc);
    } else if (!strcmp(argv[1], "failed-resize")) {
        shape(&pps, 3, 1);
        allocation = 0; fail_at = 1;
        if (ff_vvc_frame_thread_init(fc) != AVERROR(ENOMEM))
            return 3;
        allocation = fail_at = 0;
        if (ff_vvc_frame_thread_init(fc) < 0)
            return 3;
        ff_vvc_frame_thread_free(fc);
    } else if (!strcmp(argv[1], "allocation")) {
        for (int n = 1; n <= 5; n++) {
            shape(&pps, 3, 1);
            allocation = 0; fail_at = n;
            if (ff_vvc_frame_thread_init(fc) != AVERROR(ENOMEM) || fc->ft || locks || conditions)
                return 3;
            shape(&pps, 2, 1);
            fail_at = allocation = 0;
            if (ff_vvc_frame_thread_init(fc) < 0)
                return 3;
        }
        ff_vvc_frame_thread_free(fc);
    } else if (!strcmp(argv[1], "grid")) {
        grid(fc->ft);
        fc->ft->ret = AVERROR_INVALIDDATA;
        fc->ft->row_progress[0] = 1;
        fc->ft->rows[0].col_progress[1] = 1;
        fc->ft->tasks[1].score[VVC_TASK_STAGE_RECON] = 9;
        const VVCFrameThread *prior = fc->ft;
        if (ff_vvc_frame_thread_init(fc) < 0 || fc->ft != prior)
            return 4;
        grid(fc->ft);
        shape(&pps, 3, 2);
        if (ff_vvc_frame_thread_init(fc) < 0)
            return 4;
        grid(fc->ft);
        ff_vvc_frame_thread_free(fc);
    } else if (!strcmp(argv[1], "wait")) {
        VVCContext *s = calloc(1, sizeof(*s));
        Wait w = {.decoder = s, .frame = fc};
        pthread_t worker;
        fc->ft->nb_scheduled_tasks = 1;
        fc->ft->nb_scheduled_listeners = 1;
        fc->ft->ret = AVERROR_INVALIDDATA;
        pthread_create(&worker, NULL, drain, &w);
        clear_after_wait(fc->ft, &fc->ft->nb_scheduled_tasks, 1);
        clear_after_wait(fc->ft, &fc->ft->nb_scheduled_listeners, 2);
        pthread_join(worker, NULL);
        if (finished != 1 || w.status != AVERROR_INVALIDDATA)
            return 6;
        ff_vvc_frame_thread_free(fc);
        free(s);
    } else if (!strcmp(argv[1], "invalid-slices")) {
        VVCContext *s = calloc(1, sizeof(*s));
        const uint32_t address[2] = {0,0};
        EntryPoint ep = {.ctu_start = 0, .ctu_end = 2};
        SliceContext sc = {.eps = &ep, .nb_eps = 1, .sh = {.ctb_addr_in_curr_slice = address}};
        SliceContext *slices[] = {&sc};
        fc->slices = slices;
        fc->nb_slices = 1;
        int duplicate = ff_vvc_frame_submit(s, fc);
        if (ff_vvc_frame_thread_init(fc) < 0)
            return 5;
        ep.ctu_end = 1;
        int missing = ff_vvc_frame_submit(s, fc);
        if (duplicate != AVERROR_INVALIDDATA || missing != AVERROR_INVALIDDATA)
            return 5;
        printf("%d %d\n", duplicate, missing);
        ff_vvc_frame_thread_free(fc);
        free(s);
    }
    free(raw);
    free(fc);
    return locks != 0 || conditions != 0;
}
