/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/executor.h"
static void capture(FFExecutor *, FFTask *);
#define ff_executor_execute capture
#include "libavcodec/vvc/thread.c"
#undef ff_executor_execute

#if defined(CONFIG_LIBVIVE_VVC_THREADS) && CONFIG_LIBVIVE_VVC_THREADS
static int task_is_stage_ready(VVCTask *t, int delta)
{
    uint64_t yes;
    av_assert0(vive_vtg_ready_after((uintptr_t)t, t->stage, delta, &yes));
    return yes;
}
static void task_stage_done(VVCTask *t, VVCContext *ctx)
{
    av_assert0(vive_vvc_thread_complete((uintptr_t)ctx, (uintptr_t)t->fc->ft,
                                        (uint64_t)(int64_t)t->rx, (uint64_t)(int64_t)t->ry, t->stage));
}
#endif

static void capture(FFExecutor *exec, FFTask *raw)
{
    VVCTask *task = (void *)raw;
    printf(" queue %d/%d/%d", task->rs, task->stage, raw->priority);
}

static uint8_t threshold(VVCTask *t, int stage)
{
    t->stage = stage;
    atomic_store(&t->score[stage], 0);
    while (!task_is_stage_ready(t, 0))
        atomic_fetch_add(&t->score[stage], 1);
    return atomic_load(&t->score[stage]);
}

static void edges(VVCFrameContext *fc)
{
    VVCContext ctx = { 0 };
    VVCFrameThread *ft = fc->ft;
    uint8_t goals[VVC_TASK_STAGE_LAST];
    for (int stage = 2; stage < VVC_TASK_STAGE_LAST; stage++)
        goals[stage] = threshold(&ft->tasks[0], stage);
    /* The last dependency submits the real destination, so queue order
     * and priority are visible independently of the final atomic counts. */
    for (int source = 1; source < VVC_TASK_STAGE_LAST; source++)
        for (int dest = 2; dest < VVC_TASK_STAGE_LAST; dest++)
            for (int y = -1; y <= ft->ctu_height; y++)
                for (int x = -1; x <= ft->ctu_width; x++) {
                    for (int rs = 0; rs < ft->ctu_count; rs++) {
                        VVCTask *t = &ft->tasks[rs];
                        t->stage = dest;
                        for (int k = 0; k < VVC_TASK_STAGE_LAST; k++)
                            atomic_store(&t->score[k], k == dest ? goals[dest] - 1 : 0);
                    }
                    VVCTask origin = { .stage = source, .rx = x, .ry = y, .fc = fc };
                    printf("edge %d %d %d %d", source, dest, x, y);
                    task_stage_done(&origin, &ctx);
                    putchar('\n');
                }
}

static void picture(int width, int height)
{
    VVCFrameContext *fc = av_mallocz(sizeof(*fc));
    VVCSPS *sps = av_mallocz(sizeof(*sps));
    H266RawSPS *raw = av_mallocz(sizeof(*raw));
    VVCPPS pps = { .ctb_width = width, .ctb_height = height, .ctb_count = width * height };
    EntryPoint ep = { 0 };
    H266RawSliceHeader *header = av_mallocz(sizeof(*header));
    SliceContext sc = { .eps = &ep, .nb_eps = 1, .sh.r = header };
    SliceContext *slices[] = { &sc, &sc };
    fc->slices = slices;
    header->sh_slice_type = VVC_SLICE_TYPE_I;
    sps->r = raw;
    sps->ctb_size_y = 64;
    pps.ctb_to_row_bd = av_calloc(height + 1, sizeof(*pps.ctb_to_row_bd));
    pps.ctb_to_col_bd = av_calloc(width + 1, sizeof(*pps.ctb_to_col_bd));
    fc->tab.slice_idx = av_calloc(pps.ctb_count, sizeof(*fc->tab.slice_idx));
    fc->ps.pps = &pps;
    fc->ps.sps = sps;
    for (int y = 0; y < height; y++) {
        pps.ctb_to_row_bd[y] = y / 3 * 3;
        for (int x = 0; x < width; x++)
            fc->tab.slice_idx[y * width + x] = (x + y/2) & 1;
    }
    pps.ctb_to_row_bd[height] = height;
    if (ff_vvc_frame_thread_init(fc) < 0)
        exit(2);
    printf("picture %d %d\n", width, height);
    for (int rs = 0; rs < pps.ctb_count; rs++) {
        VVCTask *t = &fc->ft->tasks[rs];
        t->sc = &sc;
        t->ep = &ep;
        printf("seed %d", rs);
        for (int stage = 0; stage < VVC_TASK_STAGE_LAST; stage++)
            printf(" %u", atomic_load(&t->score[stage]));
        putchar('\n');
    }
    for (int sync = 0; sync <= 1; sync++) {
        raw->sps_entropy_coding_sync_enabled_flag = sync;
        for (int rs = 0; rs < pps.ctb_count; rs++) {
            VVCTask *t = &fc->ft->tasks[rs];
            atomic_store(&t->target_inter_score, rs % 7);
            printf("ready %d %d", sync, rs);
            for (int stage = 0; stage < VVC_TASK_STAGE_LAST; stage++)
                printf(" %u", threshold(t, stage));
            putchar('\n');
        }
    }
    raw->sps_entropy_coding_sync_enabled_flag = 0;
    edges(fc);
    ff_vvc_frame_thread_free(fc);
    av_free(fc->tab.slice_idx); av_free(pps.ctb_to_row_bd); av_free(pps.ctb_to_col_bd);
    av_free(header); av_free(raw); av_free(sps); av_free(fc);
}

int main(void)
{
    const int dims[][2] = { {1,1}, {1,5}, {5,1}, {3,3}, {8,4} };
    for (int i = 0; i < FF_ARRAY_ELEMS(dims); i++)
        picture(dims[i][0], dims[i][1]);
    return 0;
}

