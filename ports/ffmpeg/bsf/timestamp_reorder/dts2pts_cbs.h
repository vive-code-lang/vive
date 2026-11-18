/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg owns the decoded CBS fragment for the lifetime of these borrows. */
bool ff_vive_d2p_avc_slice(uint64_t ref, uint64_t index, uint64_t *sps, uint64_t *header)
{
    DTS2PTSCall *call = d2p_call(ref);
    const CodedBitstreamH264Context *cbs = call->s->cbc->priv_data;
    const H264RawSlice *slice = call->s->au.units[index].content;
    if (!cbs->active_sps) {
        av_log(call->ctx, AV_LOG_ERROR, "No active SPS for a slice\n");
        return false;
    }
    *sps = (uintptr_t)cbs->active_sps;
    *header = (uintptr_t)&slice->header;
    return true;
}

bool ff_vive_d2p_avc_structure(uint64_t params, uint64_t slice, uint64_t *frame_only,
                               uint64_t *field, uint64_t *bottom, uint64_t *ref,
                               uint64_t *number, uint64_t *frame_bits)
{
    const H264RawSPS *sps = (const H264RawSPS *)(uintptr_t)params;
    const H264RawSliceHeader *h = (const H264RawSliceHeader *)(uintptr_t)slice;
    *frame_only = sps->frame_mbs_only_flag;
    *field = h->field_pic_flag;
    *bottom = h->bottom_field_flag;
    *ref = h->nal_unit_header.nal_ref_idc;
    *number = h->frame_num;
    *frame_bits = sps->log2_max_frame_num_minus4;
    return true;
}

bool ff_vive_d2p_avc_order(uint64_t params, uint64_t slice, uint64_t *kind,
                           uint64_t *bits, uint64_t *low, uint64_t *delta_bottom,
                           uint64_t *delta0, uint64_t *delta1)
{
    const H264RawSPS *sps = (const H264RawSPS *)(uintptr_t)params;
    const H264RawSliceHeader *h = (const H264RawSliceHeader *)(uintptr_t)slice;
    *kind = sps->pic_order_cnt_type;
    *bits = sps->log2_max_pic_order_cnt_lsb_minus4;
    *low = h->pic_order_cnt_lsb;
    *delta_bottom = h->delta_pic_order_cnt_bottom;
    *delta0 = h->delta_pic_order_cnt[0];
    *delta1 = h->delta_pic_order_cnt[1];
    return true;
}

bool ff_vive_d2p_avc_cycle(uint64_t params, uint64_t *count, uint64_t *nonref, uint64_t *field)
{
    const H264RawSPS *sps = (const H264RawSPS *)(uintptr_t)params;
    *count = sps->num_ref_frames_in_pic_order_cnt_cycle;
    *nonref = sps->offset_for_non_ref_pic;
    *field = sps->offset_for_top_to_bottom_field;
    return true;
}

bool ff_vive_d2p_avc_offset(uint64_t params, uint64_t index, uint64_t *offset)
{
    const H264RawSPS *sps = (const H264RawSPS *)(uintptr_t)params;
    *offset = sps->offset_for_ref_frame[index];
    return true;
}

bool ff_vive_d2p_avc_marking(uint64_t slice, uint64_t *adaptive, uint64_t *count)
{
    const H264RawSliceHeader *h = (const H264RawSliceHeader *)(uintptr_t)slice;
    *adaptive = h->adaptive_ref_pic_marking_mode_flag;
    *count = FF_ARRAY_ELEMS(h->mmco);
    return true;
}

bool ff_vive_d2p_avc_operation(uint64_t slice, uint64_t index, uint64_t *op)
{
    const H264RawSliceHeader *h = (const H264RawSliceHeader *)(uintptr_t)slice;
    *op = h->mmco[index].memory_management_control_operation;
    return true;
}

bool ff_vive_d2p_hevc_first(uint64_t ref, uint64_t index, uint64_t *first)
{
    const H265RawSlice *slice = d2p_call(ref)->s->au.units[index].content;
    *first = slice && slice->header.first_slice_segment_in_pic_flag;
    return true;
}

bool ff_vive_d2p_hevc_slice(uint64_t ref, uint64_t index, uint64_t *bits, uint64_t *low,
                            uint64_t *tid)
{
    DTS2PTSCall *call = d2p_call(ref);
    const CodedBitstreamH265Context *cbs = call->s->cbc->priv_data;
    const H265RawSlice *slice = call->s->au.units[index].content;
    if (!cbs->active_sps) {
        av_log(call->ctx, AV_LOG_ERROR, "No active SPS for a slice\n");
        return false;
    }
    *bits = cbs->active_sps->log2_max_pic_order_cnt_lsb_minus4;
    *low = slice->header.slice_pic_order_cnt_lsb;
    *tid = slice->header.nal_unit_header.nuh_temporal_id_plus1;
    return true;
}

bool ff_vive_d2p_hevc_limits(uint64_t ref, uint64_t *reorder, uint64_t *latency)
{
    const CodedBitstreamH265Context *cbs = d2p_call(ref)->s->cbc->priv_data;
    if (!cbs->active_vps)
        return false;
    *reorder = cbs->active_vps->vps_max_num_reorder_pics[0];
    *latency = cbs->active_vps->vps_max_latency_increase_plus1[0];
    return true;
}
