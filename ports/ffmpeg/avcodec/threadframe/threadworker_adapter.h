/* SPDX-License-Identifier: LGPL-2.1-or-later */
static DecodedFrames *wk_queue(uint64_t q) { return (DecodedFrames *)(uintptr_t)q; }
static AVFrame *wk_frame(uint64_t f) { return (AVFrame *)(uintptr_t)f; }
static AVPacket *wk_packet(uint64_t p) { return (AVPacket *)(uintptr_t)p; }

static void wk_transfer_hw(AVCodecContext *ctx, FrameThreadContext *p)
{
    FFSWAP(const AVHWAccel *, ctx->hwaccel, p->stash_hwaccel);
    FFSWAP(void *, ctx->hwaccel_context, p->stash_hwaccel_context);
    FFSWAP(void *, ctx->internal->hwaccel_priv_data, p->stash_hwaccel_priv);
}

bool ff_wk_size(uint64_t queue, uint64_t *used, uint64_t *capacity)
{
    *used = wk_queue(queue)->nb_f;
    *capacity = wk_queue(queue)->nb_f_allocated;
    return true;
}
bool ff_wk_grow(uint64_t queue, uint64_t count, uint64_t *allocated)
{
    DecodedFrames *df = wk_queue(queue);
    AVFrame **slots = av_realloc_array(df->f, count, sizeof(*slots));
    if (slots) df->f = slots;
    *allocated = !!slots;
    return true;
}
bool ff_wk_new_frame(uint64_t queue, uint64_t i, uint64_t *present)
{
    wk_queue(queue)->f[i] = av_frame_alloc();
    *present = !!wk_queue(queue)->f[i];
    return true;
}
bool ff_wk_capacity(uint64_t queue, uint64_t count)
{
    wk_queue(queue)->nb_f_allocated = count;
    return true;
}
bool ff_wk_count(uint64_t queue, uint64_t count)
{
    wk_queue(queue)->nb_f = count;
    return true;
}
bool ff_wk_at(uint64_t queue, uint64_t i, uint64_t *frame)
{
    *frame = (uintptr_t)wk_queue(queue)->f[i];
    return true;
}
bool ff_wk_put(uint64_t queue, uint64_t i, uint64_t frame)
{
    wk_queue(queue)->f[i] = wk_frame(frame);
    return true;
}
bool ff_wk_dispose(uint64_t queue, uint64_t i)
{
    av_frame_free(&wk_queue(queue)->f[i]);
    return true;
}
bool ff_wk_dispose_array(uint64_t queue)
{
    av_freep(&wk_queue(queue)->f);
    return true;
}
bool ff_wk_buffered(uint64_t frame, uint64_t *present)
{
    *present = !!wk_frame(frame)->buf[0];
    return true;
}
bool ff_wk_check_free(uint64_t frame)
{
    av_assert0(!wk_frame(frame)->buf[0]);
    return true;
}
bool ff_wk_move_frame(uint64_t dst, uint64_t src)
{
    av_frame_move_ref(wk_frame(dst), wk_frame(src));
    return true;
}
bool ff_wk_io(uint64_t thread, uint64_t *ctx, uint64_t *queue, uint64_t *packet)
{
    PerThreadContext *p = tf_thread(thread);
    *ctx = (uintptr_t)p->avctx;
    *queue = (uintptr_t)&p->df;
    *packet = (uintptr_t)p->avpkt;
    return true;
}
bool ff_wk_locks(uint64_t thread, uint64_t *main_mutex, uint64_t *input, uint64_t *progress, uint64_t *changed, uint64_t *output)
{
    PerThreadContext *p = tf_thread(thread);
    *main_mutex = (uintptr_t)&p->mutex;
    *input = (uintptr_t)&p->input_cond;
    *progress = (uintptr_t)&p->progress_mutex;
    *changed = (uintptr_t)&p->progress_cond;
    *output = (uintptr_t)&p->output_cond;
    return true;
}
bool ff_wk_signal(uint64_t cond)
{
    pthread_cond_signal((pthread_cond_t *)(uintptr_t)cond);
    return true;
}
bool ff_wk_state(uint64_t thread, uint64_t relaxed, uint64_t *value)
{
    *value = relaxed ? atomic_load_explicit(&tf_thread(thread)->state, memory_order_relaxed)
                     : atomic_load(&tf_thread(thread)->state);
    return true;
}
bool ff_wk_state_set(uint64_t thread, uint64_t value)
{
    atomic_store(&tf_thread(thread)->state, (int)value);
    return true;
}
bool ff_wk_die(uint64_t thread, uint64_t *die)
{
    *die = tf_thread(thread)->die;
    return true;
}
bool ff_wk_name(uint64_t thread)
{
    thread_set_name(tf_thread(thread));
    return true;
}
bool ff_wk_hardware_before(uint64_t thread)
{
    av_assert0(!tf_thread(thread)->hwaccel_serializing);
    return true;
}
bool ff_wk_hardware_after(uint64_t ctx)
{
    av_assert0(!tf_ctx(ctx)->hwaccel || (ffhwaccel(tf_ctx(ctx)->hwaccel)->caps_internal & HWACCEL_CAP_THREAD_SAFE));
    return true;
}
bool ff_wk_clear_hw(uint64_t thread, uint64_t ctx)
{
    tf_ctx(ctx)->hwaccel = NULL;
    tf_ctx(ctx)->hwaccel_context = NULL;
    tf_ctx(ctx)->internal->hwaccel_priv_data = NULL;
    tf_thread(thread)->hwaccel_serializing = 0;
    return true;
}
bool ff_wk_async(uint64_t thread, uint64_t *busy)
{
    *busy = tf_thread(thread)->async_serializing;
    return true;
}
bool ff_wk_finish_async(uint64_t thread)
{
    tf_thread(thread)->async_serializing = 0;
    return true;
}
bool ff_wk_decode(uint64_t ctx, uint64_t frame, uint64_t *rc)
{
    *rc = (uint32_t)ff_decode_receive_frame_internal(tf_ctx(ctx), wk_frame(frame));
    return true;
}
bool ff_wk_result(uint64_t thread, uint64_t value)
{
    tf_thread(thread)->result = (int32_t)value;
    return true;
}
bool ff_wk_empty(uint64_t packet, uint64_t *empty)
{
    *empty = AVPACKET_IS_EMPTY(wk_packet(packet));
    return true;
}
bool ff_wk_move_packet(uint64_t dst, uint64_t src)
{
    av_packet_move_ref(wk_packet(dst), wk_packet(src));
    return true;
}
bool ff_wk_unref_packet(uint64_t packet)
{
    av_packet_unref(wk_packet(packet));
    return true;
}
bool ff_wk_draining(uint64_t ctx, uint64_t *enabled)
{
    *enabled = tf_ctx(ctx)->internal->draining;
    return true;
}
bool ff_wk_set_draining(uint64_t ctx)
{
    tf_ctx(ctx)->internal->draining = 1;
    return true;
}
bool ff_wk_delayed(uint64_t ctx, uint64_t *enabled)
{
    *enabled = !!(tf_ctx(ctx)->codec->capabilities & AV_CODEC_CAP_DELAY);
    return true;
}
bool ff_wk_read_packet(uint64_t ctx, uint64_t packet, uint64_t *rc)
{
    *rc = (uint32_t)ff_decode_get_packet(tf_ctx(ctx), wk_packet(packet));
    return true;
}
bool ff_wk_set_debug(uint64_t thread, uint64_t ctx)
{
    atomic_store_explicit(&tf_thread(thread)->debug_threads, !!(tf_ctx(ctx)->debug & FF_DEBUG_THREADS), memory_order_relaxed);
    return true;
}
bool ff_wk_previous(uint64_t parent, uint64_t *previous)
{
    *previous = (uintptr_t)tf_parent(parent)->prev_thread;
    return true;
}
bool ff_wk_hardware_safe(uint64_t thread, uint64_t *safe)
{
    av_assert0(!tf_thread(thread)->avctx->hwaccel || tf_thread(thread)->hwaccel_threadsafe);
    *safe = tf_thread(thread)->hwaccel_threadsafe;
    return true;
}
bool ff_wk_swap(uint64_t thread, uint64_t parent)
{
    AVCodecContext *ctx = tf_thread(thread)->avctx;
    FrameThreadContext *p = tf_parent(parent);
    wk_transfer_hw(ctx, p);
    return true;
}
bool ff_wk_positions(uint64_t parent, uint64_t *send, uint64_t *receive)
{
    *send = tf_parent(parent)->next_decoding;
    *receive = tf_parent(parent)->next_finished;
    return true;
}
bool ff_wk_threads(uint64_t ctx, uint64_t *count)
{
    *count = (uint32_t)tf_ctx(ctx)->thread_count;
    return true;
}
bool ff_wk_submitted(uint64_t parent, uint64_t thread, uint64_t index)
{
    tf_parent(parent)->prev_thread = tf_thread(thread);
    tf_parent(parent)->next_decoding = (int)index;
    return true;
}
bool ff_wk_read_index(uint64_t parent, uint64_t index)
{
    tf_parent(parent)->next_finished = (int)index;
    return true;
}
bool ff_wk_thread_at(uint64_t parent, uint64_t index, uint64_t *thread)
{
    *thread = (uintptr_t)&tf_parent(parent)->threads[index];
    return true;
}
bool ff_wk_ctx(uint64_t thread, uint64_t *ctx)
{
    *ctx = (uintptr_t)tf_thread(thread)->avctx;
    return true;
}
bool ff_wk_pool(uint64_t ctx, uint64_t *parent)
{
    *parent = (uintptr_t)tf_ctx(ctx)->internal->thread_ctx;
    return true;
}
bool ff_wk_outputs(uint64_t parent, uint64_t *queue, uint64_t *packet, uint64_t *result)
{
    *queue = (uintptr_t)&tf_parent(parent)->df;
    *packet = (uintptr_t)tf_parent(parent)->next_pkt;
    *result = (uint32_t)tf_parent(parent)->result;
    return true;
}
bool ff_wk_parent_result(uint64_t parent, uint64_t result)
{
    tf_parent(parent)->result = (int32_t)result;
    return true;
}
bool ff_wk_collect_result(uint64_t parent, uint64_t thread)
{
    tf_parent(parent)->result = tf_thread(thread)->result;
    tf_thread(thread)->result = 0;
    return true;
}
bool ff_wk_swap_frames(uint64_t parent, uint64_t thread)
{
    FFSWAP(DecodedFrames, tf_parent(parent)->df, tf_thread(thread)->df);
    return true;
}
bool ff_wk_reset_ring(uint64_t parent)
{
    tf_parent(parent)->next_decoding = tf_parent(parent)->next_finished = 0;
    tf_parent(parent)->prev_thread = NULL;
    return true;
}
bool ff_wk_flush_codec(uint64_t ctx)
{
    avcodec_flush_buffers(tf_ctx(ctx));
    return true;
}
bool ff_wk_is_copy(uint64_t ctx, uint64_t *yes)
{
    *yes = tf_ctx(ctx)->internal->is_copy;
    return true;
}
bool ff_wk_copy_ref(uint64_t ctx, uint64_t offset)
{
    AVCodecContext *avctx = tf_ctx(ctx);
    PerThreadContext *p = avctx->internal->thread_ctx;
    const void *ref;
    char *dst = (char *)avctx->priv_data + offset;
    av_assert1(memcpy(&ref, dst, sizeof(ref)) && !ref);
    memcpy(&ref, (const char *)p->parent->threads[0].avctx->priv_data + offset, sizeof(ref));
    av_assert1(ref);
    av_refstruct_replace(dst, ref);
    return true;
}

static attribute_align_arg void *frame_worker_thread(void *p)
{
    av_assert0(vive_thread_worker_loop((uintptr_t)p, (uint32_t)AVERROR(ENOMEM), (uint32_t)AVERROR(EAGAIN)));
    return NULL;
}
int ff_thread_receive_frame(AVCodecContext *ctx, AVFrame *frame, unsigned flags)
{
    uint64_t rc;
    av_assert0(vive_thread_worker_receive((uintptr_t)ctx, (uintptr_t)frame,
               !!(flags & AV_CODEC_RECEIVE_FRAME_FLAG_SYNCHRONOUS), (uint32_t)AVERROR_EOF, &rc));
    return (int32_t)rc;
}
av_cold void ff_thread_flush(AVCodecContext *ctx) { av_assert0(vive_thread_worker_flush((uintptr_t)ctx)); }
int ff_thread_get_packet(AVCodecContext *ctx, AVPacket *pkt)
{
    uint64_t rc;
    av_assert0(vive_thread_worker_packet((uintptr_t)ctx, (uintptr_t)pkt, (uint32_t)AVERROR_EOF,
                                        (uint32_t)AVERROR(EAGAIN), &rc));
    return (int32_t)rc;
}
av_cold enum ThreadingStatus ff_thread_sync_ref(AVCodecContext *ctx, size_t offset)
{
    uint64_t rc;
    av_assert0(vive_thread_worker_sync_ref((uintptr_t)ctx, offset, &rc));
    return (enum ThreadingStatus)rc;
}
