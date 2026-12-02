/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_ENCODER_THREADS_LOCAL
#include VIVE_ENCODER_THREADS_LOCAL
#else
#include <vive_encoder_threads.h>
#endif
#include "libavutil/avassert.h"

static AVCodecContext *et_ctx(uint64_t h) { return (AVCodecContext *)(uintptr_t)h; }
/* Pending workers occupy [0, pending). Only the parent changes the count. */
typedef struct { ThreadContext pool; unsigned pending; } ViveEncoderPool;

static ThreadContext *et_pool(uint64_t h) { return (ThreadContext *)(uintptr_t)h; }
static Task *et_task(uint64_t h) { return (Task *)(uintptr_t)h; }

static uint16_t **et_matrix(AVCodecContext *ctx, uint64_t kind)
{
    if (kind == 0) return &ctx->intra_matrix;
    if (kind == 1) return &ctx->chroma_intra_matrix;
    return &ctx->inter_matrix;
}
static void *attribute_align_arg et_worker(void *ctx)
{
    av_assert0(vive_encoder_worker((uintptr_t)ctx));
    return NULL;
}

bool ff_eq_pool(uint64_t ctx, uint64_t *state)
{
    *state = (uintptr_t)et_ctx(ctx)->internal->frame_thread_encoder;
    return true;
}
bool ff_eq_locks(uint64_t state, uint64_t *dispatch, uint64_t *ready, uint64_t *finished, uint64_t *completed)
{
    ThreadContext *p=et_pool(state);
    *dispatch=(uintptr_t)&p->task_fifo_mutex;
    *ready=(uintptr_t)&p->task_fifo_cond;
    *finished=(uintptr_t)&p->finished_task_mutex;
    *completed=(uintptr_t)&p->finished_task_cond;
    return true;
}
bool ff_eq_lock(uint64_t mutex) { return pthread_mutex_lock((pthread_mutex_t *)(uintptr_t)mutex) == 0; }
bool ff_eq_unlock(uint64_t mutex) { return pthread_mutex_unlock((pthread_mutex_t *)(uintptr_t)mutex) == 0; }
bool ff_eq_wait(uint64_t cond, uint64_t mutex)
{
    return pthread_cond_wait((pthread_cond_t *)(uintptr_t)cond,(pthread_mutex_t *)(uintptr_t)mutex) == 0;
}
bool ff_eq_signal(uint64_t cond) { return pthread_cond_signal((pthread_cond_t *)(uintptr_t)cond) == 0; }
bool ff_eq_broadcast(uint64_t cond) { return pthread_cond_broadcast((pthread_cond_t *)(uintptr_t)cond) == 0; }
bool ff_eq_exiting(uint64_t state, uint64_t *yes) { *yes = atomic_load(&et_pool(state)->exit); return true; }
bool ff_eq_size(uint64_t state, uint64_t *n) { *n = et_pool(state)->max_tasks; return true; }
bool ff_eq_write(uint64_t state, uint64_t *index) { *index = et_pool(state)->task_index; return true; }
bool ff_eq_read(uint64_t state, uint64_t *index) { *index = et_pool(state)->next_task_index; return true; }
bool ff_eq_result(uint64_t state, uint64_t *index) { *index = et_pool(state)->finished_task_index; return true; }
bool ff_eq_claim(uint64_t state, uint64_t index) { et_pool(state)->next_task_index = (unsigned)index; return true; }
bool ff_eq_submit(uint64_t state, uint64_t index) { et_pool(state)->task_index = (unsigned)index; return true; }
bool ff_eq_retire(uint64_t state, uint64_t index)
{
    et_pool(state)->finished_task_index = (unsigned)index;
    return true;
}
bool ff_eq_task(uint64_t state, uint64_t index, uint64_t *job)
{
    *job = (uintptr_t)&et_pool(state)->tasks[index];
    return true;
}
bool ff_eq_encode(uint64_t ctx, uint64_t job, uint64_t *rc)
{
    Task *t=et_task(job);
    *rc=(uint32_t)ff_encode_encode_cb(et_ctx(ctx),t->outdata,t->indata,&t->got_packet);
    return true;
}
bool ff_eq_publish(uint64_t job, uint64_t rc)
{
    et_task(job)->return_code = (int32_t)rc;
    et_task(job)->finished = 1;
    return true;
}
bool ff_eq_close_ctx(uint64_t ctx)
{
    AVCodecContext *c=et_ctx(ctx);
    avcodec_free_context(&c);
    return true;
}
bool ff_eq_move_frame(uint64_t job, uint64_t frame)
{
    av_frame_move_ref(et_task(job)->indata,(AVFrame *)(uintptr_t)frame);
    return true;
}
bool ff_eq_done(uint64_t job, uint64_t *yes) { *yes = et_task(job)->finished; return true; }
bool ff_eq_clear(uint64_t job) { et_task(job)->finished = 0; return true; }
bool ff_eq_take(uint64_t packet, uint64_t job)
{
    av_packet_move_ref((AVPacket *)(uintptr_t)packet,et_task(job)->outdata);
    return true;
}
bool ff_eq_got(uint64_t addr, uint64_t job) { *(int *)(uintptr_t)addr = et_task(job)->got_packet; return true; }
bool ff_eq_return(uint64_t job, uint64_t *rc) { *rc=(uint32_t)et_task(job)->return_code; return true; }
bool ff_eq_threads(uint64_t ctx, uint64_t *n) { *n=(uint32_t)et_ctx(ctx)->thread_count; return true; }
bool ff_en_requested(uint64_t ctx, uint64_t *yes) { *yes=!!(et_ctx(ctx)->thread_type & FF_THREAD_FRAME); return true; }
bool ff_en_capable(uint64_t ctx, uint64_t *yes)
{
    *yes=!!(et_ctx(ctx)->codec->capabilities & AV_CODEC_CAP_FRAME_THREADS);
    return true;
}
bool ff_en_settings(uint64_t ctx, uint64_t *count, uint64_t *mjpeg, uint64_t *huffyuv, uint64_t *fixed, uint64_t *pass1)
{
    AVCodecContext *c=et_ctx(ctx);
    *count = (uint32_t)c->thread_count;
    *mjpeg = c->codec_id==AV_CODEC_ID_MJPEG;
    *huffyuv = c->codec_id==AV_CODEC_ID_HUFFYUV || c->codec_id==AV_CODEC_ID_FFVHUFF;
    *fixed = !!(c->flags & AV_CODEC_FLAG_QSCALE);
    *pass1 = !!(c->flags & AV_CODEC_FLAG_PASS1);
    return true;
}
bool ff_en_set_count(uint64_t ctx, uint64_t n) { et_ctx(ctx)->thread_count = (int32_t)n; return true; }
bool ff_en_cpus(uint64_t *n) { *n=(uint32_t)av_cpu_count(); return true; }
bool ff_en_option(uint64_t ctx, uint64_t nondeterministic, uint64_t *rc, uint64_t *value)
{
    int64_t v;
    int err=av_opt_get_int(et_ctx(ctx)->priv_data, nondeterministic ? "non_deterministic" : "context", 0, &v);
    *rc=(uint32_t)err;
    *value=err<0 ? 0 : (uint64_t)v;
    return true;
}
bool ff_en_warn(uint64_t ctx, uint64_t reason)
{
    AVCodecContext *c=et_ctx(ctx);
    switch (reason) {
    case 0:
        av_log(c, AV_LOG_DEBUG, "Forcing thread count to 1 for MJPEG encoding, use -thread_type slice "
               "or a constant quantizer if you want to use multiple cpu cores\n");
        break;
    case 1:
        av_log(c, AV_LOG_WARNING, "MJPEG CBR encoding works badly with frame multi-threading, consider "
               "using -threads 1, -thread_type slice or a constant quantizer.\n");
        break;
    case 2:
        av_log(c, AV_LOG_WARNING, "Forcing thread count to 1 for huffyuv encoding with first pass or context 1\n");
        break;
    default:
        av_log(c, AV_LOG_ERROR, "ff_frame_thread_encoder_init failed\n");
    }
    return true;
}
bool ff_en_alloc(uint64_t ctx, uint64_t *state)
{
    AVCodecContext *a=et_ctx(ctx);
    av_assert0(!a->internal->frame_thread_encoder);
    ThreadContext *p=a->internal->frame_thread_encoder=av_mallocz(sizeof(ViveEncoderPool));
    if (p) p->parent_avctx=a;
    *state=(uintptr_t)p;
    return true;
}
bool ff_en_init_group(uint64_t state, uint64_t *rc)
{
    *rc=(uint32_t)ff_pthread_init(et_pool(state),thread_ctx_offsets);
    return true;
}
bool ff_en_destroy_group(uint64_t state) { ff_pthread_free(et_pool(state),thread_ctx_offsets); return true; }
bool ff_en_init_exit(uint64_t state) { atomic_init(&et_pool(state)->exit,0); return true; }
bool ff_en_stop(uint64_t state) { atomic_store(&et_pool(state)->exit,1); return true; }
bool ff_en_size(uint64_t state, uint64_t n) { et_pool(state)->max_tasks=(unsigned)n; return true; }
bool ff_en_input(uint64_t job, uint64_t *ok)
{
    et_task(job)->indata=av_frame_alloc();
    *ok=!!et_task(job)->indata;
    return true;
}
bool ff_en_packet(uint64_t job, uint64_t *ok)
{
    et_task(job)->outdata=av_packet_alloc();
    *ok=!!et_task(job)->outdata;
    return true;
}
bool ff_en_free_input(uint64_t job) { av_frame_free(&et_task(job)->indata); return true; }
bool ff_en_free_packet(uint64_t job) { av_packet_free(&et_task(job)->outdata); return true; }
bool ff_en_pending(uint64_t state, uint64_t *n)
{
    *n = ((ViveEncoderPool *)et_pool(state))->pending;
    return true;
}
bool ff_en_join(uint64_t state)
{
    ViveEncoderPool *p = (ViveEncoderPool *)et_pool(state);
    if (pthread_join(p->pool.worker[p->pending - 1], NULL))
        return false;
    --p->pending;
    return true;
}
bool ff_en_release(uint64_t ctx) { av_freep(&et_ctx(ctx)->internal->frame_thread_encoder); return true; }
bool ff_en_parameters(uint64_t *par) { *par=(uintptr_t)avcodec_parameters_alloc(); return true; }
bool ff_en_free_parameters(uint64_t par)
{
    AVCodecParameters *p=(AVCodecParameters *)(uintptr_t)par;
    avcodec_parameters_free(&p);
    return true;
}
bool ff_en_from(uint64_t par, uint64_t ctx, uint64_t *rc)
{
    *rc=(uint32_t)avcodec_parameters_from_context((AVCodecParameters *)(uintptr_t)par,et_ctx(ctx));
    return true;
}
bool ff_en_to(uint64_t child, uint64_t par, uint64_t *rc)
{
    *rc=(uint32_t)avcodec_parameters_to_context(et_ctx(child),(AVCodecParameters *)(uintptr_t)par);
    return true;
}
bool ff_en_new_ctx(uint64_t ctx, uint64_t *child)
{
    *child=(uintptr_t)avcodec_alloc_context3(et_ctx(ctx)->codec);
    return true;
}
bool ff_en_copy_options(uint64_t dst, uint64_t src, uint64_t specific, uint64_t *rc)
{
    void *d=specific ? et_ctx(dst)->priv_data : (void *)et_ctx(dst);
    void *s=specific ? et_ctx(src)->priv_data : (void *)et_ctx(src);
    *rc=(uint32_t)av_opt_copy(d,s);
    return true;
}
bool ff_en_private(uint64_t ctx, uint64_t *has) { *has=!!et_ctx(ctx)->codec->priv_class; return true; }
bool ff_en_disable(uint64_t child)
{
    et_ctx(child)->thread_count=1;
    et_ctx(child)->active_thread_type &= ~FF_THREAD_FRAME;
    return true;
}
bool ff_en_has_matrix(uint64_t ctx, uint64_t kind, uint64_t *has) { *has=!!*et_matrix(et_ctx(ctx),kind); return true; }
bool ff_en_matrix(uint64_t dst, uint64_t src, uint64_t kind, uint64_t *ok)
{
    uint16_t **target=et_matrix(et_ctx(dst),kind);
    *target=av_memdup(*et_matrix(et_ctx(src),kind),64*sizeof(**target));
    *ok=!!*target;
    return true;
}
bool ff_en_callbacks(uint64_t dst, uint64_t src)
{
    AVCodecContext *d=et_ctx(dst), *s=et_ctx(src);
    d->opaque=s->opaque;
    d->get_encode_buffer=s->get_encode_buffer;
    d->execute=s->execute;
    d->execute2=s->execute2;
    d->stats_in=s->stats_in;
    return true;
}
bool ff_en_open(uint64_t child, uint64_t parent, uint64_t *rc)
{
    *rc=(uint32_t)avcodec_open2(et_ctx(child),et_ctx(parent)->codec,NULL);
    return true;
}
bool ff_en_bind(uint64_t child, uint64_t state)
{
    av_assert0(!et_ctx(child)->internal->frame_thread_encoder);
    et_ctx(child)->internal->frame_thread_encoder=et_pool(state);
    return true;
}
bool ff_en_launch(uint64_t state, uint64_t i, uint64_t child, uint64_t *rc)
{
    ViveEncoderPool *p = (ViveEncoderPool *)et_pool(state);
    *rc = (uint32_t)AVERROR(pthread_create(&p->pool.worker[i], NULL, et_worker, et_ctx(child)));
    if (!*rc) ++p->pending;
    return true;
}
bool ff_en_active(uint64_t ctx) { et_ctx(ctx)->active_thread_type=FF_THREAD_FRAME; return true; }

av_cold int ff_frame_thread_encoder_init(AVCodecContext *ctx)
{
    uint64_t rc;
    av_assert0(vive_encoder_pool_init((uintptr_t)ctx, MAX_THREADS, (uint32_t)AVERROR(ENOMEM),
                                      (uint32_t)AVERROR(EINVAL), &rc));
    return (int32_t)rc;
}
av_cold void ff_frame_thread_encoder_free(AVCodecContext *ctx)
{
    av_assert0(vive_encoder_pool_free((uintptr_t)ctx));
}
int ff_thread_video_encode_frame(AVCodecContext *ctx, AVPacket *pkt, AVFrame *frame, int *got)
{
    uint64_t rc;
    av_assert1(!*got);
    av_assert0(vive_encoder_submit((uintptr_t)ctx, (uintptr_t)pkt, (uintptr_t)frame, (uintptr_t)got, &rc));
    return (int32_t)rc;
}
