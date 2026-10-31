/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_lifetime_exports.h"

static WavpackContext *wv_state(uint64_t context)
{
    return (WavpackContext *)(uintptr_t)context;
}

bool ff_vive_wv_peek_ref(uint64_t context, uint64_t slot, uint64_t *value)
{
    WavpackContext *s = wv_state(context);
    if (slot == 0) *value = (uintptr_t)s->dsdctx;
    else if (slot == 1) *value = (uintptr_t)s->curr_progress;
    else *value = (uintptr_t)s->prev_progress;
    return true;
}

bool ff_vive_wv_store_ref(uint64_t context, uint64_t slot, uint64_t value)
{
    WavpackContext *s = wv_state(context);
    if (slot == 0) s->dsdctx = (DSDContext *)(uintptr_t)value;
    else if (slot == 1) s->curr_progress = (ThreadProgress *)(uintptr_t)value;
    else s->prev_progress = (ThreadProgress *)(uintptr_t)value;
    return true;
}

bool ff_vive_wv_take_ref(uint64_t context, uint64_t slot, uint64_t *value)
{
    ff_vive_wv_peek_ref(context, slot, value);
    return ff_vive_wv_store_ref(context, slot, 0);
}

bool ff_vive_wv_ref(uint64_t value, uint64_t *copy)
{
    *copy = value ? (uintptr_t)av_refstruct_ref((void *)(uintptr_t)value) : 0;
    return true;
}

bool ff_vive_wv_unref_object(uint64_t value)
{
    void *reference = (void *)(uintptr_t)value;
    av_refstruct_unref(&reference);
    return true;
}

bool ff_vive_wv_dsd_count(uint64_t context, uint64_t channels)
{
    wv_state(context)->dsd_channels = channels;
    return true;
}

bool ff_vive_wv_new_dsd(uint64_t size, uint64_t *value)
{
    *value = (uintptr_t)av_refstruct_allocz(size);
    return true;
}

bool ff_vive_wv_seed_channel(uint64_t value, uint64_t index, uint64_t seed)
{
    DSDContext *channel = (DSDContext *)(uintptr_t)value + index;
    memset(channel->buf, seed, sizeof(channel->buf));
    return true;
}

bool ff_vive_wv_dsd_table(uint64_t context)
{
    ff_init_dsd_data();
    return true;
}

bool ff_vive_wv_new_epoch(uint64_t context, uint64_t *value)
{
    *value = (uintptr_t)av_refstruct_pool_get(wv_state(context)->progress_pool);
    return true;
}

bool ff_vive_wv_finish_thread(uint64_t context)
{
    ff_thread_finish_setup(wv_state(context)->avctx);
    return true;
}

#if HAVE_THREADS
static av_cold int progress_pool_init_cb(AVRefStructOpaque opaque, void *obj);
static void progress_pool_reset_cb(AVRefStructOpaque opaque, void *obj);
static av_cold void progress_pool_free_entry_cb(AVRefStructOpaque opaque, void *obj);
#endif

bool ff_vive_wv_open_context(uint64_t context, uint64_t av, uint64_t count, uint64_t *first)
{
    WavpackContext *s = wv_state(context);
    s->avctx = (AVCodecContext *)(uintptr_t)av;
    s->fdec_num = count;
#if HAVE_THREADS
    *first = ff_thread_sync_ref(s->avctx, offsetof(WavpackContext, progress_pool)) == FF_THREAD_IS_FIRST_THREAD;
#else
    *first = 0;
#endif
    return true;
}

bool ff_vive_wv_new_pool(uint64_t context, uint64_t *value)
{
#if HAVE_THREADS
    *value = (uintptr_t)av_refstruct_pool_alloc_ext(sizeof(ThreadProgress), AV_REFSTRUCT_POOL_FLAG_FREE_ON_INIT_ERROR, NULL,
                                                     progress_pool_init_cb, progress_pool_reset_cb, progress_pool_free_entry_cb, NULL);
#else
    *value = 0;
#endif
    return true;
}

bool ff_vive_wv_store_pool(uint64_t context, uint64_t value)
{
    wv_state(context)->progress_pool = (AVRefStructPool *)(uintptr_t)value;
    return true;
}

bool ff_vive_wv_take_pool(uint64_t context, uint64_t *value)
{
    WavpackContext *s = wv_state(context);
    *value = (uintptr_t)s->progress_pool;
    s->progress_pool = NULL;
    return true;
}

bool ff_vive_wv_end_pool(uint64_t value)
{
    AVRefStructPool *pool = (AVRefStructPool *)(uintptr_t)value;
    av_refstruct_pool_uninit(&pool);
    return true;
}

bool ff_vive_wv_frame_array(uint64_t context, uint64_t size, uint64_t *allocated)
{
    WavpackContext *s = wv_state(context);
    WavpackFrameContext **vector = av_realloc_array(s->fdec, size, sizeof(*vector));
    if (vector) s->fdec = vector;
    *allocated = !!vector;
    return true;
}

bool ff_vive_wv_new_block(uint64_t context, uint64_t *value)
{
    WavpackFrameContext *block = av_mallocz(sizeof(*block));
    if (block) block->avctx = wv_state(context)->avctx;
    *value = (uintptr_t)block;
    return true;
}

bool ff_vive_wv_store_block(uint64_t context, uint64_t index, uint64_t count, uint64_t value)
{
    WavpackContext *s = wv_state(context);
    s->fdec[index] = (WavpackFrameContext *)(uintptr_t)value;
    s->fdec_num = count;
    return true;
}

bool ff_vive_wv_take_block(uint64_t context, uint64_t index, uint64_t *value)
{
    WavpackContext *s = wv_state(context);
    *value = (uintptr_t)s->fdec[index];
    s->fdec[index] = NULL;
    return true;
}

bool ff_vive_wv_free_block(uint64_t value)
{
    av_free((void *)(uintptr_t)value);
    return true;
}

bool ff_vive_wv_end_blocks(uint64_t context)
{
    WavpackContext *s = wv_state(context);
    av_freep(&s->fdec);
    s->fdec_num = 0;
    return true;
}
