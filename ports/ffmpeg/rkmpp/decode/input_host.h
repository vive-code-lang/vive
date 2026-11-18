/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libavcodec/rkmppdec.c, Copyright (c) 2017 Lionel CHAZALLON.
 */
bool ff_vive_rkd_make_packet(uint64_t handle, uint64_t source, uint64_t *r, uint64_t *empty)
{
    RK_JOB;
    const AVPacket *p = j->avctx->internal->in_pkt;
    const uint8_t *data = NULL;
    int size = 0;
    int64_t pts = 0;
    if (source == 1) {
        ff_decode_get_extradata(j->avctx, &data, &size);
        pts = p->pts;
    } else if (source == 0) {
        data = p->data; size = p->size; pts = p->pts;
    }
    *r = (int64_t)mpp_packet_init(&j->packet, (void *)data, size);
    *empty = !data;
    if (!*r) mpp_packet_set_pts(j->packet, pts);
    return true;
}
RK_ACTION(packet_eos, mpp_packet_set_eos(j->packet))
RK_RESULT(submit, j->decoder->mpi->decode_put_packet(j->decoder->ctx, j->packet))
RK_ACTION(finish_packet, mpp_packet_deinit(&j->packet))
RK_RESULT(eos, !!j->decoder->eos_reached)
RK_ACTION(mark_eos, j->decoder->eos_reached = 1)
bool ff_vive_rkd_used(uint64_t handle, uint64_t *r, uint64_t *count)
{
    RK_JOB; RK_S32 used = 0;
    *r = (int64_t)j->decoder->mpi->control(j->decoder->ctx, MPP_DEC_GET_STREAM_COUNT, &used);
    *count = (uint32_t)used;
    return true;
}
RK_RESULT(packet_size, j->avctx->internal->in_pkt->size)
RK_RESULT(next, ff_decode_get_packet(j->avctx, j->avctx->internal->in_pkt))
RK_ACTION(unref_packet, av_packet_unref(j->avctx->internal->in_pkt))

bool ff_vive_rkd_send(uint64_t handle, uint64_t *r)
{
    RK_JOB;
    return vive_rkd_send(handle, j->avctx->internal->in_pkt->size, j->decoder->first_packet,
                         j->avctx->extradata_size, MPP_ERR_BUFFER_FULL, AVERROR_UNKNOWN, AVERROR(EAGAIN), r);
}

static int rkmpp_receive_frame(AVCodecContext *avctx, AVFrame *out)
{
    RKDecode j = rk_decode_job(avctx, out);
    uint64_t r;
    av_assert0(vive_rkd_receive((uintptr_t)&j, AVERROR(EAGAIN), AVERROR_EOF, &r));
    return (int)r;
}
