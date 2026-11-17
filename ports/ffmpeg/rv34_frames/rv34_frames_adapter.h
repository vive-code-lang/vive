/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ff_bitstream_state.h"
#include "libavutil/avassert.h"
#ifdef VIVE_RV34_FRAMES_LOCAL
#include VIVE_RV34_FRAMES_LOCAL
#else
#include "rv34_frames.h"
#endif

typedef struct ViveRV34Job {
    RV34DecContext *r;
    AVCodecContext *av;
    const AVCodecContext *from;
    AVFrame *output;
    const AVPacket *packet;
    int *got;
    SliceInfo probe;
} ViveRV34Job;

static inline ViveRV34Job *rv34_driver_job(uint64_t job)
{
    return (ViveRV34Job *)(uintptr_t)job;
}

#include "rv34_slice_host.h"
#include "rv34_lifetime_host.h"
#include "rv34_frame_host.h"

av_cold int ff_rv34_decode_init(AVCodecContext *avctx)
{
    ViveRV34Job j = { .av = avctx, .r = avctx->priv_data };
    uint64_t rc;
    av_assert0(vive_rv34_open((uintptr_t)&j, AVERROR(ENOMEM), &rc));
    return (int)rc;
}

int ff_rv34_decode_update_thread_context(AVCodecContext *dst, const AVCodecContext *src)
{
    ViveRV34Job j = { .av = dst, .r = dst->priv_data, .from = src };
    const RV34DecContext *from = src->priv_data;
    uint64_t rc;
    av_assert0(vive_rv34_update((uintptr_t)&j, dst == src, from->s.context_initialized,
                                AVERROR(ENOMEM), &rc));
    return (int)rc;
}

int ff_rv34_decode_frame(AVCodecContext *avctx, AVFrame *pict, int *got_picture, AVPacket *packet)
{
    ViveRV34Job j = { .av = avctx, .r = avctx->priv_data, .output = pict, .packet = packet, .got = got_picture };
    uint64_t rc;
    int threaded = HAVE_THREADS && (avctx->active_thread_type & FF_THREAD_FRAME);
    av_assert0(vive_rv34_frame(packet->data, packet->size, (uintptr_t)&j, avctx->skip_frame, threaded,
                               !!j.r->loop_filter, AVERROR_INVALIDDATA, AVERROR(ENOMEM), &rc));
    return (int)rc;
}

av_cold int ff_rv34_decode_end(AVCodecContext *avctx)
{
    ViveRV34Job j = { .av = avctx, .r = avctx->priv_data };
    uint64_t rc;
    av_assert0(vive_rv34_close((uintptr_t)&j, &rc));
    return (int)rc;
}
