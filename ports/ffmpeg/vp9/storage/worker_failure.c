/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "config.h"
#include "libavutil/mem.h"

/* Only arm the allocator while the real decoder is replacing a tile table.
 * The first allocation holds the workers and coders, the second the progress. */
static unsigned failure, allocations;
static void *test_calloc(size_t n, size_t bytes)
{
    return ++allocations == failure ? NULL : av_calloc(n, bytes);
}
static void *test_malloc_array(size_t n, size_t bytes)
{
    return ++allocations == failure ? NULL : av_malloc_array(n, bytes);
}
#define av_calloc test_calloc
#define av_malloc_array test_malloc_array
#include "libavcodec/vp9.c"
#undef av_calloc
#undef av_malloc_array

static int check_change(int sliced, int warm, unsigned allocation, int retry)
{
    AVCodecContext *avctx = avcodec_alloc_context3(&ff_vp9_decoder.p);
    avctx->thread_count = sliced ? 4 : 1;
    avctx->thread_type = sliced ? FF_THREAD_SLICE : 0;
    if (avcodec_open2(avctx, &ff_vp9_decoder.p, NULL) < 0)
        return 1;
    VP9Context *s = avctx->priv_data;
    s->sb_rows = 1;
    if (warm && vp9_replace_tile_storage(avctx, 1, 1, sliced ? 4 : 1) < 0)
        return 2;
    VP9TileData *old = s->td;
    VPXRangeCoder *coder = warm ? old->c_b : NULL;
#if HAVE_THREADS
    atomic_int *progress = s->entries;
    if (progress)
        atomic_init(progress, 5);
#endif
    s->sb_rows = 2;
    unsigned workers = sliced ? 2 : 1, coders = sliced ? 4 : 2;
    allocations = 0;
    failure = allocation;
    int err = vp9_replace_tile_storage(avctx, 2, workers, coders);
    failure = 0;
    if (err != AVERROR(ENOMEM) || s->td != old || s->active_tile_cols != warm ||
        s->s.h.tiling.tile_cols != warm || (old && old->c_b != coder))
        return 3;
#if HAVE_THREADS
    if (s->entries != progress || (progress && atomic_load(progress) != 5))
        return 4;
#endif
    if (retry) {
        if (!s->tile_rebuild_pending || vp9_replace_tile_storage(avctx, 2, workers, coders) < 0 ||
            s->tile_rebuild_pending || s->active_tile_cols != workers || s->s.h.tiling.tile_cols != 2)
            return 5;
        VPXRangeCoder *base = (VPXRangeCoder *)(s->td + workers);
        for (unsigned i = 0; i < workers; i++)
            if (s->td[i].s != s || s->td[i].c_b != base + i * coders)
                return 6;
    }
    avcodec_free_context(&avctx);
    return 0;
}

int main(void)
{
    for (int sliced = 0; sliced <= HAVE_THREADS; sliced++)
        for (int warm = 0; warm <= 1; warm++)
            for (unsigned allocation = 1; allocation <= 1 + sliced; allocation++)
                for (int retry = 0; retry <= 1; retry++) {
                    int rc = check_change(sliced, warm, allocation, retry);
                    if (rc) {
                        fprintf(stderr, "slice %d, live workers %d, allocation %u, retry %d: failure %d\n",
                                sliced, warm, allocation, retry, rc);
                        return rc;
                    }
                }
    puts("VP9 worker allocation failures preserve ownership across retry and close");
    return 0;
}
