/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "flush_api.h"
static H264Context *vdcf_h(uint64_t raw) { return (H264Context *)(uintptr_t)raw; }

bool vdcf_drop_refs(uint64_t h) { ff_h264_remove_all_refs(vdcf_h(h)); return true; }
bool vdcf_order(uint64_t raw, uint64_t frame, uint64_t offset, uint64_t msb, uint64_t lsb)
{
    H264POCContext *p = &vdcf_h(raw)->poc;
    p->prev_frame_num = frame; p->prev_frame_num_offset = offset;
    p->prev_poc_msb = (int32_t)msb; p->prev_poc_lsb = (int32_t)lsb;
    return true;
}
bool vdcf_seek_order(uint64_t raw, uint64_t poc, uint64_t interlaced)
{
    vdcf_h(raw)->next_outputed_poc = (int32_t)poc;
    vdcf_h(raw)->prev_interlaced_frame = interlaced;
    return true;
}
bool vdcf_previous(uint64_t h, uint64_t frame) { vdcf_h(h)->poc.prev_frame_num = (int32_t)frame; return true; }
bool vdcf_current(uint64_t h, uint64_t *pic) { *pic = (uintptr_t)vdcf_h(h)->cur_pic_ptr; return true; }
bool vdcf_clear_ref(uint64_t pic) { ((H264Picture *)(uintptr_t)pic)->reference = 0; return true; }
bool vdcf_delayed(uint64_t h, uint64_t i, uint64_t *p) { *p = (uintptr_t)vdcf_h(h)->delayed_pic[i]; return true; }
bool vdcf_store_delayed(uint64_t h, uint64_t i, uint64_t p)
{
    vdcf_h(h)->delayed_pic[i] = (H264Picture *)(uintptr_t)p;
    return true;
}
bool vdcf_release_ec(uint64_t h) { ff_h264_unref_picture(&vdcf_h(h)->last_pic_for_ec); return true; }
bool vdcf_seek_state(uint64_t raw, uint64_t first, uint64_t recovery, uint64_t recovered,
                     uint64_t slice, uint64_t reset)
{
    H264Context *h = vdcf_h(raw);
    h->first_field = first; h->recovery_frame = (int32_t)recovery;
    h->frame_recovered = recovered; h->current_slice = slice; h->mmco_reset = reset;
    return true;
}
bool vdcf_forget_sei(uint64_t h) { ff_h264_sei_uninit(&vdcf_h(h)->sei); return true; }
bool vdcf_release_dpb(uint64_t h, uint64_t i) { ff_h264_unref_picture(&vdcf_h(h)->DPB[i]); return true; }
bool vdcf_release_current(uint64_t raw)
{
    H264Context *h = vdcf_h(raw);
    h->cur_pic_ptr = NULL;
    ff_h264_unref_picture(&h->cur_pic);
    return true;
}
bool vdcf_flush_state(uint64_t h, uint64_t y, uint64_t gray)
{
    vdcf_h(h)->mb_y = y; vdcf_h(h)->non_gray = gray; return true;
}
bool vdcf_free_tables(uint64_t h) { ff_h264_free_tables(vdcf_h(h)); return true; }
bool vdcf_initialized(uint64_t h, uint64_t state) { vdcf_h(h)->context_initialized = state; return true; }
bool vdcf_hw_flush(uint64_t h) { FF_HW_SIMPLE_CALL(vdcf_h(h)->avctx, flush); return true; }

static void idr(H264Context *h)
{
    vive_avc_decoder_idr((uintptr_t)h, (uint8_t *)h->last_pocs, sizeof(h->last_pocs), HAVE_BIGENDIAN);
}
void ff_h264_flush_change(H264Context *h)
{
    vive_avc_decoder_seek((uintptr_t)h, (uint8_t *)h->last_pocs, sizeof(h->last_pocs), HAVE_BIGENDIAN);
}
static void h264_decode_flush(AVCodecContext *avctx)
{
    H264Context *h = avctx->priv_data;
    vive_avc_decoder_flush((uintptr_t)h, (uint8_t *)h->last_pocs, sizeof(h->last_pocs), HAVE_BIGENDIAN,
                           FF_ARRAY_ELEMS(h->delayed_pic), FF_ARRAY_ELEMS(h->DPB), FF_HW_HAS_CB(avctx, flush));
}
