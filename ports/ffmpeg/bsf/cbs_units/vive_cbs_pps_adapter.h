/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_job.h>

bool ff_vive_cbs_open_output(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    int err = ff_cbs_init(j->output, j->bsf->par_in->codec_id, j->bsf);
    if (err < 0)
        return vive_cbs_status(j, err);
    CodedBitstreamContext *c = *j->output;
    c->trace_enable = 1;
    c->trace_level = AV_LOG_TRACE;
    c->trace_context = c;
    c->trace_write_callback = ff_cbs_trace_write_log;
    return true;
}

bool ff_vive_cbs_writable_unit(uint64_t ref, uint64_t index)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    return vive_cbs_status(j, ff_cbs_make_unit_writable(*j->input, &j->fragment->units[index]));
}

bool ff_vive_cbs_set_pps(uint64_t ref, uint64_t index, uint64_t qp, uint64_t weighted)
{
    H264RawPPS *pps = vive_cbs_job(ref)->fragment->units[index].content;
    pps->pic_init_qp_minus26 = qp;
    pps->weighted_pred_flag = weighted;
    return true;
}

bool ff_vive_cbs_slice_qp(uint64_t ref, uint64_t index, uint64_t *initial, uint64_t *delta)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    const CodedBitstreamH264Context *c = (*j->input)->priv_data;
    const H264RawSlice *slice = j->fragment->units[index].content;
    *initial = c->pps[slice->header.pic_parameter_set_id]->pic_init_qp_minus26;
    *delta = slice->header.slice_qp_delta;
    return true;
}

bool ff_vive_cbs_set_slice_qp(uint64_t ref, uint64_t index, uint64_t delta)
{
    H264RawSlice *slice = vive_cbs_job(ref)->fragment->units[index].content;
    slice->header.slice_qp_delta = delta;
    return true;
}

bool ff_vive_cbs_write_fragment(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    return vive_cbs_status(j, ff_cbs_write_fragment_data(*j->output, j->fragment));
}

bool ff_vive_cbs_replace_side(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    uint8_t *data = av_packet_new_side_data(j->packet, AV_PKT_DATA_NEW_EXTRADATA,
                                           j->fragment->data_size);
    if (!data)
        return vive_cbs_status(j, AVERROR(ENOMEM));
    memcpy(data, j->fragment->data, j->fragment->data_size);
    return true;
}

bool ff_vive_cbs_invalid_data(uint64_t ref)
{
    vive_cbs_job(ref)->error = AVERROR_INVALIDDATA;
    return true;
}

static int h264_redundant_pps_init(AVBSFContext *bsf)
{
    CBSBSFContext *s = bsf->priv_data;
    ViveCBSJob j = { bsf, NULL, &s->input, &s->output, &s->fragment, AVERROR(EINVAL) };
    return vive_cbs_pps_init((uintptr_t)&j, !!bsf->par_in->extradata) ? 0 : j.error;
}

static int h264_redundant_pps_filter(AVBSFContext *bsf, AVPacket *pkt)
{
    CBSBSFContext *s = bsf->priv_data;
    ViveCBSJob j = { bsf, pkt, &s->input, &s->output, &s->fragment, AVERROR(EINVAL) };
    return vive_cbs_pps_packet((uintptr_t)&j) ? 0 : j.error;
}
