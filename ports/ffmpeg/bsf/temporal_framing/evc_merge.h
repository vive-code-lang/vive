/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_temporal_framing.h>

typedef struct EVCMergeCall {
    AVBSFContext *bsf;
    EVCFMergeContext *s;
    AVPacket *out;
    GetBitContext bits;
    int error;
} EVCMergeCall;

static EVCMergeCall *evcm(uint64_t job)
{
    return (EVCMergeCall *)(uintptr_t)job;
}

bool ff_vive_evc_available(uint64_t job, uint64_t *remaining, uint64_t *assembled)
{
    EVCFMergeContext *s = evcm(job)->s;
    *remaining = s->in->size;
    *assembled = s->au_buffer.data_size;
    return true;
}

bool ff_vive_evc_receive(uint64_t job, uint64_t *state)
{
    EVCMergeCall *call = evcm(job);
    av_packet_unref(call->s->in);
    int ret = ff_bsf_get_packet_ref(call->bsf, call->s->in);
    *state = ret < 0 ? (ret == AVERROR_EOF ? 1 : 2) : 0;
    if (ret < 0)
        call->error = ret;
    return true;
}

bool ff_vive_evc_props(uint64_t job, uint64_t *buffered, uint64_t *incoming_pts, uint64_t *buffered_pts)
{
    EVCFMergeContext *s = evcm(job)->s;
    *buffered = !!s->buffer_pkt->data;
    *incoming_pts = s->in->pts != AV_NOPTS_VALUE;
    *buffered_pts = s->buffer_pkt->pts != AV_NOPTS_VALUE;
    return true;
}

bool ff_vive_evc_retain(uint64_t job)
{
    EVCMergeCall *call = evcm(job);
    av_packet_unref(call->s->buffer_pkt);
    int ret = av_packet_ref(call->s->buffer_pkt, call->s->in);
    if (ret < 0)
        call->error = ret;
    return ret >= 0;
}

bool ff_vive_evc_read_nal(uint64_t job, uint64_t *error, uint64_t *length,
                          uint64_t *kind, uint64_t *tid)
{
    EVCMergeCall *call = evcm(job);
    const AVPacket *in = call->s->in;
    if (!vive_temporal_evc_nal(in->data, in->size, error, length, kind, tid))
        return false;
    if (*error > 0 && *error < 4)
        return true;
    int ret = init_get_bits8(&call->bits, in->data + EVC_NALU_LENGTH_PREFIX_SIZE, *length);
    if (ret < 0) {
        call->error = ret;
        av_log(call->bsf, AV_LOG_ERROR, "Parsing of NAL unit failed\n");
        return false;
    }
    skip_bits(&call->bits, 16);
    return true;
}

static bool evc_parse_result(EVCMergeCall *call, int ret, const char *message)
{
    if (ret >= 0)
        return true;
    call->error = ret;
    if (message)
        av_log(call->bsf, AV_LOG_ERROR, "%s\n", message);
    av_log(call->bsf, AV_LOG_ERROR, "Parsing of NAL unit failed\n");
    return false;
}

bool ff_vive_evc_sps(uint64_t job)
{
    EVCMergeCall *call = evcm(job);
    return evc_parse_result(call, ff_evc_parse_sps(&call->bits, &call->s->ps), "SPS parsing error");
}

bool ff_vive_evc_pps(uint64_t job)
{
    EVCMergeCall *call = evcm(job);
    return evc_parse_result(call, ff_evc_parse_pps(&call->bits, &call->s->ps), "PPS parsing error");
}

bool ff_vive_evc_slice(uint64_t job, uint64_t kind, uint64_t tid, uint64_t *profile,
                       uint64_t *poc, uint64_t *previous)
{
    EVCMergeCall *call = evcm(job);
    EVCFMergeContext *s = call->s;
    EVCParserSliceHeader sh;
    int ret = ff_evc_parse_slice_header(&call->bits, &sh, &s->ps, kind);
    if (!evc_parse_result(call, ret, "Slice header parsing error"))
        return false;
    ret = ff_evc_derive_poc(&s->ps, &sh, &s->poc, kind, tid);
    if (!evc_parse_result(call, ret, NULL))
        return false;
    const EVCParserPPS *pps = s->ps.pps[sh.slice_pic_parameter_set_id];
    *profile = s->ps.sps[pps->pps_seq_parameter_set_id]->profile_idc;
    *poc = s->poc.PicOrderCntVal;
    *previous = s->poc.prevPicOrderCntVal;
    return true;
}

bool ff_vive_evc_invalid(uint64_t job, uint64_t reason, uint64_t length)
{
    EVCMergeCall *call = evcm(job);
    if (reason == 2)
        av_log(call->bsf, AV_LOG_ERROR, "Invalid NAL unit size: (%u)\n", (unsigned)length);
    else if (reason == 4 || reason == 5) {
        av_log(call->bsf, AV_LOG_ERROR, "%s", reason == 4 ? "Invalid NAL unit header\n" :
                                                         "Invalid NAL unit type: (-1)\n");
        av_log(call->bsf, AV_LOG_ERROR, "Parsing of NAL unit failed\n");
    } else if (reason == 6) {
        call->error = AVERROR(ERANGE);
        av_log(call->bsf, AV_LOG_ERROR, "Assembled packet is too big\n");
    }
    return false;
}

bool ff_vive_evc_append(uint64_t job, uint64_t length)
{
    EVCFMergeContext *s = evcm(job)->s;
    AccessUnitBuffer *au = &s->au_buffer;
    size_t size = au->data_size + length;
    uint8_t *data = av_fast_realloc(au->data, &au->capacity, size);
    if (!data) {
        av_freep(&au->data);
        return false;
    }
    au->data = data;
    if (!vive_temporal_copy(s->in->data, length, data + au->data_size, length))
        return false;
    au->data_size = size;
    s->in->data += length;
    s->in->size -= length;
    return true;
}

bool ff_vive_evc_emit(uint64_t job)
{
    EVCMergeCall *call = evcm(job);
    EVCFMergeContext *s = call->s;
    AVPacket *pkt = s->buffer_pkt;
    size_t size = s->au_buffer.data_size;
    av_packet_unref(s->in);
    s->au_buffer.data_size = 0;
    av_buffer_unref(&pkt->buf);
    int ret = av_buffer_realloc(&pkt->buf, size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (ret < 0) {
        call->error = ret;
        return false;
    }
    pkt->data = pkt->buf->data;
    pkt->size = size;
    av_packet_move_ref(call->out, pkt);
    if (!vive_temporal_copy(s->au_buffer.data, size, call->out->data, size))
        return false;
    memset(call->out->data + size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return true;
}

static int evc_frame_merge_filter(AVBSFContext *bsf, AVPacket *out)
{
    EVCFMergeContext *s = bsf->priv_data;
    EVCMergeCall call = { .bsf = bsf, .s = s, .out = out, .error = AVERROR_INVALIDDATA };
    uint64_t status;
    if (!vive_temporal_evc_merge((uintptr_t)&call, INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE, &status)) {
        av_packet_unref(s->in);
        av_packet_unref(s->buffer_pkt);
        s->au_buffer.data_size = 0;
        return call.error;
    }
    return status == 2 ? AVERROR_INVALIDDATA : status == 1 ? call.error : 0;
}
