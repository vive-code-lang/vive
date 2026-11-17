/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_decoder.h"

typedef uint64_t DWord;
typedef struct VVCDriver {
    VVCContext *s;
    AVCodecContext *avctx;
    AVFrame *output;
    AVPacket *packet;
    int *got;
} VVCDriver;
static inline VVCDriver *vdrv(DWord word) { return (VVCDriver *)(uintptr_t)word; }

#define VDRV_STATUS(name, ...) bool ff_vive_vdrv_##name(DWord job, DWord *status) { \
    VVCDriver *j = vdrv(job); *status = (__VA_ARGS__); return true; }
#define VDRV_INDEX_STATUS(name, ...) bool ff_vive_vdrv_##name(DWord job, DWord index, DWord *status) { \
    VVCDriver *j = vdrv(job); VVCFrameContext *fc = &j->s->fcs[index]; *status = (__VA_ARGS__); return true; }
#define VDRV_ACTION(name, ...) bool ff_vive_vdrv_##name(DWord job) { \
    VVCDriver *j = vdrv(job); __VA_ARGS__; return true; }
#define VDRV_INDEX_ACTION(name, ...) bool ff_vive_vdrv_##name(DWord job, DWord index) { \
    VVCDriver *j = vdrv(job); VVCFrameContext *fc = &j->s->fcs[index]; __VA_ARGS__; return true; }

VDRV_STATUS(open_cbs, ff_cbs_init(&j->s->cbc, AV_CODEC_ID_VVC, j->avctx))
VDRV_STATUS(read_extra, ff_cbs_read_extradata_from_codec(j->s->cbc, &j->s->current_frame, j->avctx))
VDRV_INDEX_STATUS(open_context, frame_context_init(fc, j->avctx))
VDRV_STATUS(have_contexts, j->s->fcs != NULL)
VDRV_INDEX_STATUS(wait, ff_vvc_frame_wait(j->s, fc))
VDRV_INDEX_STATUS(finish, frame_end(j->s, fc))
VDRV_INDEX_STATUS(ready, fc->output_frame->buf[0] != NULL)
VDRV_INDEX_ACTION(move, av_frame_move_ref(j->output, fc->output_frame))
VDRV_STATUS(got, *j->got)
VDRV_INDEX_STATUS(drain_dpb, ff_vvc_output_frame(j->s, fc, j->output, 0, 1))
VDRV_INDEX_STATUS(decode, decode_nal_units(j->s, fc, j->packet))
VDRV_INDEX_STATUS(can_submit, fc->ft != NULL && fc->ref != NULL)
VDRV_STATUS(hardware, FF_HW_SIMPLE_CALL(j->avctx, end_frame))
VDRV_INDEX_STATUS(submit, ff_vvc_frame_submit(j->s, fc))
VDRV_INDEX_ACTION(failed_software, ff_vvc_report_frame_finished(fc->ref))
VDRV_INDEX_ACTION(reset_sei, ff_vvc_sei_reset(&fc->sei))
VDRV_INDEX_ACTION(flush_dpb, ff_vvc_flush_dpb(fc))
VDRV_ACTION(free_fragment, ff_cbs_fragment_free(&j->s->current_frame))
VDRV_ACTION(close_executor, ff_vvc_executor_free(&j->s->executor))
VDRV_INDEX_ACTION(close_context, frame_context_free(fc))
VDRV_ACTION(free_contexts, av_free(j->s->fcs))
VDRV_ACTION(close_digest, ff_h274_hash_freep(&j->s->hash_ctx))
VDRV_ACTION(close_parameters, ff_vvc_ps_uninit(&j->s->ps))
VDRV_ACTION(close_cbs, ff_cbs_close(&j->s->cbc))
#undef VDRV_STATUS
#undef VDRV_INDEX_STATUS
#undef VDRV_ACTION
#undef VDRV_INDEX_ACTION

bool ff_vive_vdrv_alloc_contexts(DWord job, DWord count, DWord *ok)
{
    VVCContext *s = vdrv(job)->s;
    s->nb_fcs = count;
    s->fcs = av_calloc(count, sizeof(*s->fcs));
    *ok = s->fcs != NULL;
    return true;
}
bool ff_vive_vdrv_open_executor(DWord job, DWord threads, DWord *ok)
{
    VVCContext *s = vdrv(job)->s;
    s->executor = ff_vvc_executor_alloc(s, threads);
    *ok = s->executor != NULL;
    return true;
}
bool ff_vive_vdrv_initialized(DWord job)
{
    static AVOnce once = AV_ONCE_INIT;
    VVCContext *s = vdrv(job)->s;
    s->eos = 1;
    GDR_SET_RECOVERED(s);
    ff_thread_once(&once, init_default_scale_m);
    return true;
}
bool ff_vive_vdrv_state(DWord job, DWord *number, DWord *delayed, DWord *capacity)
{
    VVCContext *s = vdrv(job)->s;
    *number = s->nb_frames;
    *delayed = s->nb_delayed;
    *capacity = s->nb_fcs;
    return true;
}
bool ff_vive_vdrv_set_got(DWord job, DWord got)
{
    *vdrv(job)->got = got;
    return true;
}
bool ff_vive_vdrv_delay(DWord job, DWord count)
{
    vdrv(job)->s->nb_delayed = count;
    return true;
}
bool ff_vive_vdrv_prepare(DWord job, DWord index, DWord number)
{
    VVCFrameContext *fc = &vdrv(job)->s->fcs[index];
    fc->nb_slices = 0;
    fc->decode_order = number;
    return true;
}
bool ff_vive_vdrv_failed_hardware(DWord job, DWord index)
{
    VVCDriver *j = vdrv(job);
    VVCFrameContext *fc = &j->s->fcs[index];
    av_log(j->avctx, AV_LOG_ERROR, "Hardware accelerator failed to decode picture\n");
    ff_vvc_unref_frame(fc, fc->ref, ~0);
    return true;
}
bool ff_vive_vdrv_advance(DWord job, DWord number, DWord delayed)
{
    VVCContext *s = vdrv(job)->s;
    s->nb_frames = number;
    s->nb_delayed = delayed;
    return true;
}
bool ff_vive_vdrv_flushed(DWord job)
{
    VVCContext *s = vdrv(job)->s;
    s->ps.sps_id_used = 0;
    s->eos = 1;
    return true;
}

static av_cold int vvc_decode_init(AVCodecContext *avctx)
{
    VVCDriver j = { .s = avctx->priv_data, .avctx = avctx };
    DWord status;
    j.s->avctx = avctx;
    return vive_vvc_decoder_open((uintptr_t)&j, av_cpu_count(), avctx->thread_count,
                                 avctx->flags & AV_CODEC_FLAG_LOW_DELAY,
                                 avctx->extradata_size > 0 && avctx->extradata,
                                 AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}
static int vvc_decode_frame(AVCodecContext *avctx, AVFrame *out, int *got, AVPacket *pkt)
{
    VVCDriver j = { .s = avctx->priv_data, .avctx = avctx, .output = out, .packet = pkt, .got = got };
    DWord status;
    return vive_vvc_decoder_packet((uintptr_t)&j, pkt->size, avctx->hwaccel != NULL, &status) ?
           (int)status : AVERROR_INVALIDDATA;
}
static av_cold void vvc_decode_flush(AVCodecContext *avctx)
{
    VVCDriver j = { .s = avctx->priv_data, .avctx = avctx };
    vive_vvc_decoder_flush((uintptr_t)&j);
}
static av_cold int vvc_decode_free(AVCodecContext *avctx)
{
    VVCDriver j = { .s = avctx->priv_data, .avctx = avctx };
    return vive_vvc_decoder_close((uintptr_t)&j) ? 0 : AVERROR_INVALIDDATA;
}
