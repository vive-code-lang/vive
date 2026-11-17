/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_li_codec(uint64_t ctx, uint64_t *codec, uint64_t *video, uint64_t *priv, uint64_t *has_class, uint64_t *init, uint64_t *cleanup, uint64_t *close)
{
    const FFCodec *c = ffcodec(tf_ctx(ctx)->codec);
    *codec = (uintptr_t)c;
    *video = c->p.type == AVMEDIA_TYPE_VIDEO;
    *priv = c->priv_data_size;
    *has_class = !!c->p.priv_class;
    *init = !!c->init;
    *cleanup = !!(c->caps_internal & FF_CODEC_CAP_INIT_CLEANUP);
    *close = !!c->close;
    return true;
}
bool ff_li_worker_storage(uint64_t thread, uint64_t *context, uint64_t *packet, uint64_t *queue)
{
    PerThreadContext *p = tf_thread(thread);
    *context = (uintptr_t)&p->avctx;
    *packet = (uintptr_t)&p->avpkt;
    *queue = (uintptr_t)&p->df;
    return true;
}
bool ff_li_pool_storage(uint64_t parent, uint64_t *threads, uint64_t *packet, uint64_t *queue)
{
    FrameThreadContext *p = tf_parent(parent);
    *threads = (uintptr_t)&p->threads;
    *packet = (uintptr_t)&p->next_pkt;
    *queue = (uintptr_t)&p->df;
    return true;
}
bool ff_li_storage(uint64_t ctx, uint64_t *priv, uint64_t *internal, uint64_t *buffer)
{
    AVCodecContext *c = tf_ctx(ctx);
    *priv = (uintptr_t)&c->priv_data;
    *internal = (uintptr_t)&c->internal;
    *buffer = (uintptr_t)&c->hw_frames_ctx;
    return true;
}
bool ff_li_refs(uint64_t ctx, uint64_t *scope, uint64_t *input, uint64_t *properties)
{
    AVCodecInternal *in = tf_ctx(ctx)->internal;
    *scope = (uintptr_t)&in->pool;
    *input = (uintptr_t)&in->in_pkt;
    *properties = (uintptr_t)&in->last_pkt_props;
    return true;
}
bool ff_li_has_internal(uint64_t ctx, uint64_t *yes)
{
    *yes = !!tf_ctx(ctx)->internal;
    return true;
}
bool ff_li_has_private(uint64_t ctx, uint64_t *yes)
{
    *yes = !!tf_ctx(ctx)->priv_data;
    return true;
}
bool ff_li_stage(uint64_t thread, uint64_t *phase)
{
    *phase = tf_thread(thread)->thread_init;
    return true;
}
bool ff_li_mark(uint64_t thread, uint64_t phase)
{
    tf_thread(thread)->thread_init = (int)phase;
    return true;
}
bool ff_li_die(uint64_t thread)
{
    tf_thread(thread)->die = 1;
    return true;
}
bool ff_li_join(uint64_t thread)
{
    pthread_join(tf_thread(thread)->thread, NULL);
    return true;
}
bool ff_li_close(uint64_t codec, uint64_t ctx)
{
    ((const FFCodec *)(uintptr_t)codec)->close(tf_ctx(ctx));
    return true;
}
bool ff_li_free_options(uint64_t ctx)
{
    av_opt_free(tf_ctx(ctx)->priv_data);
    return true;
}
bool ff_li_free(uint64_t addr)
{
    av_freep((void *)(uintptr_t)addr);
    return true;
}
bool ff_li_unref(uint64_t addr)
{
    av_refstruct_unref((void *)(uintptr_t)addr);
    return true;
}
bool ff_li_packet_free(uint64_t addr)
{
    av_packet_free((AVPacket **)(uintptr_t)addr);
    return true;
}
bool ff_li_buffer_unref(uint64_t addr)
{
    av_buffer_unref((AVBufferRef **)(uintptr_t)addr);
    return true;
}
bool ff_li_decode_free(uint64_t ctx)
{
    ff_decode_internal_uninit(tf_ctx(ctx));
    return true;
}
bool ff_li_free_sides(uint64_t ctx)
{
    av_frame_side_data_free(&tf_ctx(ctx)->decoded_side_data, &tf_ctx(ctx)->nb_decoded_side_data);
    return true;
}
bool ff_li_destroy_locks(uint64_t object, uint64_t pool)
{
    ff_pthread_free((void *)(uintptr_t)object, pool ? thread_ctx_offsets : per_thread_offsets);
    return true;
}
bool ff_li_restore_hw(uint64_t ctx, uint64_t parent)
{
    AVCodecContext *c = tf_ctx(ctx);
    FrameThreadContext *p = tf_parent(parent);
    av_assert0(!c->hwaccel);
    wk_transfer_hw(c, p);
    return true;
}
bool ff_li_drop_pool(uint64_t ctx)
{
    av_freep(&tf_ctx(ctx)->internal->thread_ctx);
    return true;
}
bool ff_li_init_state(uint64_t thread)
{
    atomic_init(&tf_thread(thread)->state, STATE_INPUT_READY);
    return true;
}
bool ff_li_copy(uint64_t ctx, uint64_t *child)
{
    *child = (uintptr_t)av_memdup(tf_ctx(ctx), sizeof(AVCodecContext));
    return true;
}
bool ff_li_detach(uint64_t ctx)
{
    tf_ctx(ctx)->priv_data = NULL;
    tf_ctx(ctx)->decoded_side_data = NULL;
    tf_ctx(ctx)->nb_decoded_side_data = 0;
    return true;
}
bool ff_li_install(uint64_t thread, uint64_t parent, uint64_t child)
{
    tf_thread(thread)->parent = tf_parent(parent);
    tf_thread(thread)->avctx = tf_ctx(child);
    return true;
}
bool ff_li_alloc_internal(uint64_t ctx, uint64_t *present)
{
    tf_ctx(ctx)->internal = ff_decode_internal_alloc();
    *present = !!tf_ctx(ctx)->internal;
    return true;
}
bool ff_li_connect(uint64_t child, uint64_t original, uint64_t thread)
{
    tf_ctx(child)->internal->thread_ctx = tf_thread(thread);
    tf_ctx(child)->internal->progress_frame_pool = tf_ctx(original)->internal->progress_frame_pool;
    tf_ctx(child)->delay = tf_ctx(original)->delay;
    return true;
}
bool ff_li_private(uint64_t ctx, uint64_t bytes, uint64_t *present)
{
    tf_ctx(ctx)->priv_data = av_mallocz(bytes);
    *present = !!tf_ctx(ctx)->priv_data;
    return true;
}
bool ff_li_copy_options(uint64_t codec, uint64_t dst, uint64_t src, uint64_t *rc)
{
    *(const AVClass **)tf_ctx(dst)->priv_data = ((const FFCodec *)(uintptr_t)codec)->p.priv_class;
    *rc = (uint32_t)av_opt_copy(tf_ctx(dst)->priv_data, tf_ctx(src)->priv_data);
    return true;
}
bool ff_li_init_locks(uint64_t object, uint64_t pool, uint64_t *rc)
{
    *rc = (uint32_t)ff_pthread_init((void *)(uintptr_t)object, pool ? thread_ctx_offsets : per_thread_offsets);
    return true;
}
bool ff_li_packet_alloc(uint64_t addr, uint64_t *present)
{
    AVPacket **packet = (AVPacket **)(uintptr_t)addr;
    *packet = av_packet_alloc();
    *present = !!*packet;
    return true;
}
bool ff_li_frame_mt(uint64_t ctx)
{
    tf_ctx(ctx)->internal->is_frame_mt = 1;
    return true;
}
bool ff_li_is_copy(uint64_t ctx)
{
    tf_ctx(ctx)->internal->is_copy = 1;
    return true;
}
bool ff_li_open(uint64_t codec, uint64_t ctx, uint64_t *rc)
{
    *rc = (uint32_t)((const FFCodec *)(uintptr_t)codec)->init(tf_ctx(ctx));
    return true;
}
bool ff_li_sides(uint64_t ctx, uint64_t *count)
{
    *count = (uint32_t)tf_ctx(ctx)->nb_decoded_side_data;
    return true;
}
bool ff_li_clone(uint64_t dst, uint64_t src, uint64_t i, uint64_t *rc)
{
    *rc = (uint32_t)av_frame_side_data_clone(&tf_ctx(dst)->decoded_side_data, &tf_ctx(dst)->nb_decoded_side_data,
                                            tf_ctx(src)->decoded_side_data[i], 0);
    return true;
}
bool ff_li_init_debug(uint64_t thread, uint64_t ctx)
{
    atomic_init(&tf_thread(thread)->debug_threads, !!(tf_ctx(ctx)->debug & FF_DEBUG_THREADS));
    return true;
}
bool ff_li_create(uint64_t thread, uint64_t *rc)
{
    PerThreadContext *p = tf_thread(thread);
    *rc = (uint32_t)AVERROR(pthread_create(&p->thread, NULL, frame_worker_thread, p));
    return true;
}
bool ff_li_cpus(uint64_t *n)
{
    *n = (uint32_t)av_cpu_count();
    return true;
}
bool ff_li_count(uint64_t ctx, uint64_t count)
{
    tf_ctx(ctx)->thread_count = (int)count;
    return true;
}
bool ff_li_disable(uint64_t ctx)
{
    tf_ctx(ctx)->active_thread_type = 0;
    return true;
}
bool ff_li_alloc_pool(uint64_t ctx, uint64_t *parent)
{
    tf_ctx(ctx)->internal->thread_ctx = av_mallocz(sizeof(FrameThreadContext));
    *parent = (uintptr_t)tf_ctx(ctx)->internal->thread_ctx;
    return true;
}
bool ff_li_delay(uint64_t ctx, uint64_t delay)
{
    tf_ctx(ctx)->delay = (int)delay;
    return true;
}
bool ff_li_workers(uint64_t parent, uint64_t n, uint64_t *present)
{
    tf_parent(parent)->threads = av_calloc(n, sizeof(PerThreadContext));
    *present = !!tf_parent(parent)->threads;
    return true;
}

av_cold int ff_frame_thread_init(AVCodecContext *ctx)
{
    uint64_t rc;
    av_assert0(vive_thread_workers_init((uintptr_t)ctx, MAX_AUTO_THREADS, &rc));
    return (int32_t)rc;
}
av_cold void ff_frame_thread_free(AVCodecContext *ctx, int count)
{
    av_assert0(vive_thread_workers_free((uintptr_t)ctx, (uint32_t)count));
}
