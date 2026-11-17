/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "packet_api.h"
bool vdcd_start(uint64_t job, uint64_t setup, uint64_t queue)
{
    H264Context *h = vdco_job(job)->h;
    h->flags = h->avctx->flags; h->setup_finished = setup; h->nb_slice_ctx_queued = queue;
    return true;
}
bool vdcd_release_ec(uint64_t job) { return vdcf_release_ec((uintptr_t)vdco_job(job)->h); }
bool vdcd_side(uint64_t job, uint64_t *raw, uint64_t *n)
{
    size_t size = 0;
    *raw = (uintptr_t)av_packet_get_side_data(vdco_job(job)->packet, AV_PKT_DATA_NEW_EXTRADATA, &size);
    *n = size;
    return true;
}
bool vdcd_extra(uint64_t job, uint64_t raw, uint64_t n, uint64_t *status)
{
    H264Context *h = vdco_job(job)->h;
    *status = (uint32_t)ff_h264_decode_extradata((const uint8_t *)(uintptr_t)raw, n, &h->ps,
                    &h->is_avc, &h->nal_length_size, h->avctx->err_recognition, h->avctx);
    return true;
}
bool vdcd_is_avc(uint64_t job, uint64_t *value) { *value = vdco_job(job)->h->is_avc; return true; }
bool vdcd_read_nals(uint64_t job, uint64_t *index)
{
    AVCOutput *j = vdco_job(job);
    *index = (uint32_t)avc_decode_nals(j->h, j->packet->buf, j->packet->data, j->packet->size);
    return true;
}
bool vdcd_state(uint64_t job, uint64_t *pic, uint64_t *unit, uint64_t *chunks, uint64_t *slice,
                uint64_t *skip, uint64_t *y, uint64_t *height)
{
    H264Context *h = vdco_job(job)->h;
    *pic = (uintptr_t)h->cur_pic_ptr; *unit = h->nal_unit_type; *chunks = h->avctx->flags2 & AV_CODEC_FLAG2_CHUNKS;
    *slice = h->has_slice; *skip = (uint32_t)h->avctx->skip_frame;
    *y = (uint32_t)h->mb_y; *height = (uint32_t)h->mb_height;
    return true;
}
bool vdcd_field_end(uint64_t job, uint64_t *status)
{
    H264Context *h = vdco_job(job)->h;
    *status = (uint32_t)ff_h264_field_end(h, &h->slice_ctx[0], 0);
    return true;
}
bool vdcd_output(uint64_t job, uint64_t *pic) { *pic = (uintptr_t)vdco_job(job)->h->next_output_pic; return true; }
bool vdcd_finish(uint64_t job, uint64_t pic, uint64_t *status)
{
    return vive_avc_finish_output(job, pic, (uint32_t)AVERROR(ENOMEM), status);
}
bool vdcd_drain(uint64_t job, uint64_t index, uint64_t *status)
{
    return vive_avc_drain_output(job, index, (uint32_t)AVERROR(ENOMEM), status);
}
bool vdcd_no_frame(uint64_t job)
{
    av_log(vdco_job(job)->h->avctx, AV_LOG_ERROR, "no frame!\n"); return true;
}
bool vdcd_output_valid(uint64_t job)
{
    AVCOutput *j = vdco_job(job);
    av_assert0(j->dst->buf[0] || !*j->got);
    return true;
}
static int h264_decode_frame(AVCodecContext *avctx, AVFrame *dst, int *got, AVPacket *packet)
{
    AVCOutput j = { .h = avctx->priv_data, .dst = dst, .got = got, .packet = packet };
    uint64_t status;
    size_t bytes = packet->size ? (size_t)packet->size + AV_INPUT_BUFFER_PADDING_SIZE : 0;
    return vive_avc_decode_packet(packet->data, bytes, (uintptr_t)&j, (uintptr_t)packet->data,
                                  packet->size, (uint32_t)AVERROR_INVALIDDATA, &status)
           ? (int32_t)status : AVERROR_BUG;
}
