/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_OUTPUT_LOCAL
#include VIVE_AVC_OUTPUT_LOCAL
#else
#include <vive_avc_output.h>
#endif

static H264Context *avc_output_context(uint64_t job) { return (H264Context *)(uintptr_t)job; }
static H264Picture *avc_output_picture(uint64_t p) { return (H264Picture *)(uintptr_t)p; }

bool vvafo_begin(uint64_t job, uint64_t *timing, uint64_t *explode)
{
    H264Context *h = avc_output_context(job);
    h->cur_pic_ptr->f->flags &= ~AV_FRAME_FLAG_INTERLACED;
    h->cur_pic_ptr->f->repeat_pict = 0;
    *timing = h->sei.picture_timing.present;
    *explode = !!(h->avctx->err_recognition & AV_EF_EXPLODE);
    return true;
}

bool vvafo_process_timing(uint64_t job, uint64_t *code)
{
    H264Context *h = avc_output_context(job);
    *code = ff_h264_sei_process_picture_timing(&h->sei.picture_timing, h->ps.sps, h->avctx);
    return true;
}
bool vvafo_timing_error(uint64_t job)
{
    av_log(avc_output_context(job)->avctx, AV_LOG_ERROR, "Error processing a picture timing SEI\n");
    return true;
}
bool vvafo_discard_timing(uint64_t job)
{
    avc_output_context(job)->sei.picture_timing.present = 0;
    return true;
}
bool vvafo_presentation(uint64_t job, uint64_t *declared, uint64_t *structure, uint64_t *ct,
                        uint64_t *fields, uint64_t *previous, uint64_t *top, uint64_t *bottom,
                        uint64_t *poc, uint64_t *offset)
{
    H264Context *h = avc_output_context(job);
    const H264SEIPictureTiming *timing = &h->sei.picture_timing;
    *declared = h->ps.sps->pic_struct_present_flag && timing->present;
    *structure = timing->pic_struct;
    *ct = timing->ct_type;
    *fields = !!FIELD_OR_MBAFF_PICTURE(h);
    *previous = !!h->prev_interlaced_frame;
    *top = h->cur_pic_ptr->field_poc[0];
    *bottom = h->cur_pic_ptr->field_poc[1];
    *poc = h->cur_pic_ptr->poc;
    *offset = h->poc_offset;
    return true;
}
bool vvafo_fields(uint64_t job, uint64_t interlaced, uint64_t first, uint64_t repeat)
{
    H264Context *h = avc_output_context(job);
    AVFrame *f = h->cur_pic_ptr->f;
    h->prev_interlaced_frame = interlaced;
    f->repeat_pict = repeat;
    f->flags |= (interlaced ? AV_FRAME_FLAG_INTERLACED : 0) | (first ? AV_FRAME_FLAG_TOP_FIELD_FIRST : 0);
    return true;
}
bool vvafo_common_sei(uint64_t job, uint64_t seed, uint64_t *status)
{
    H264Context *h = avc_output_context(job);
    const SPS *s = h->ps.sps;
    *status = ff_h2645_sei_to_frame(h->cur_pic_ptr->f, &h->sei.common, AV_CODEC_ID_H264, h->avctx,
                                    &s->vui, s->bit_depth_luma, s->bit_depth_chroma, seed);
    return true;
}
bool vvafo_timecodes(uint64_t job, uint64_t *count)
{
    *count = avc_output_context(job)->sei.picture_timing.timecode_cnt;
    return true;
}
bool vvafo_new_timecodes(uint64_t job, uint64_t *data, uint64_t *status)
{
    H264Context *h = avc_output_context(job);
    AVFrameSideData *side = NULL;
    *status = ff_frame_new_side_data(h->avctx, h->cur_pic_ptr->f, AV_FRAME_DATA_S12M_TIMECODE,
                                     4 * sizeof(uint32_t), &side);
    *data = (uintptr_t)(side ? side->data : NULL);
    return true;
}
bool vvafo_timecode_count(uint64_t data, uint64_t count)
{
    ((uint32_t *)(uintptr_t)data)[0] = count;
    return true;
}
bool vvafo_timecode_item(uint64_t job, uint64_t data, uint64_t i)
{
    H264Context *h = avc_output_context(job);
    const H264SEITimeCode *tc = &h->sei.picture_timing.timecode[i];
    uint32_t *words = (uint32_t *)(uintptr_t)data;
    char string[AV_TIMECODE_STR_SIZE];
    words[i+1] = av_timecode_get_smpte(h->avctx->framerate, tc->dropframe, tc->hours, tc->minutes,
                                       tc->seconds, tc->frame);
    av_timecode_make_smpte_tc_string2(string, h->avctx->framerate, words[i+1], 0, 0);
    av_dict_set(&h->cur_pic_ptr->f->metadata, "timecode", string, 0);
    return true;
}
bool vvafo_consume_timecodes(uint64_t job)
{
    avc_output_context(job)->sei.picture_timing.timecode_cnt = 0;
    return true;
}

bool vvafo_stream(uint64_t job, uint64_t *cur, uint64_t *reset, uint64_t *bframe, uint64_t *strict,
                  uint64_t *restricted, uint64_t *promised, uint64_t *reorder, uint64_t *next,
                  uint64_t *recovered, uint64_t *visible, uint64_t *capacity)
{
    H264Context *h = avc_output_context(job);
    *cur = (uintptr_t)h->cur_pic_ptr;
    *reset = h->mmco_reset;
    *bframe = h->cur_pic_ptr->f->pict_type == AV_PICTURE_TYPE_B;
    *strict = h->avctx->strict_std_compliance >= FF_COMPLIANCE_STRICT;
    *restricted = h->ps.sps->bitstream_restriction_flag;
    *promised = h->ps.sps->num_reorder_frames;
    *reorder = h->avctx->has_b_frames;
    *next = h->next_outputed_poc;
    *recovered = h->frame_recovered;
    *visible = !!((h->avctx->flags & AV_CODEC_FLAG_OUTPUT_CORRUPT) || (h->avctx->flags2 & AV_CODEC_FLAG2_SHOW_ALL));
    *capacity = FF_ARRAY_ELEMS(h->last_pocs);
    return true;
}
bool vvafo_reset(uint64_t job, uint64_t picture, uint64_t value)
{
    avc_output_picture(picture)->mmco_reset = value;
    avc_output_context(job)->mmco_reset = 0;
    return true;
}
bool vvafo_picture_reset(uint64_t picture, uint64_t value)
{
    avc_output_picture(picture)->mmco_reset = value;
    return true;
}
bool vvafo_history(uint64_t job, uint64_t i, uint64_t *poc)
{
    *poc = avc_output_context(job)->last_pocs[i];
    return true;
}
bool vvafo_put_history(uint64_t job, uint64_t i, uint64_t poc)
{
    avc_output_context(job)->last_pocs[i] = poc;
    return true;
}
bool vvafo_set_reorder(uint64_t job, uint64_t reorder)
{
    avc_output_context(job)->avctx->has_b_frames = reorder;
    return true;
}
bool vvafo_note(uint64_t job, uint64_t kind, uint64_t value, uint64_t extra)
{
    AVCodecContext *c = avc_output_context(job)->avctx;
    switch (kind) {
    case 0: av_log(c, AV_LOG_VERBOSE, "Invalid POC %d<%d\n", (int)value, (int)extra); break;
    case 1: av_log(c, c->frame_num > 1 ? AV_LOG_WARNING : AV_LOG_VERBOSE,
                   "Increasing reorder buffer to %d\n", (int)value); break;
    case 2: av_log(c, AV_LOG_DEBUG, "no picture %s\n", value ? "ooo" : ""); break;
    }
    return true;
}
bool vvafo_delayed(uint64_t job, uint64_t i, uint64_t *picture)
{
    *picture = (uintptr_t)avc_output_context(job)->delayed_pic[i];
    return true;
}
bool vvafo_put_delayed(uint64_t job, uint64_t i, uint64_t picture)
{
    avc_output_context(job)->delayed_pic[i] = avc_output_picture(picture);
    return true;
}
bool vvafo_picture(uint64_t picture, uint64_t *poc, uint64_t *marker, uint64_t *ref, uint64_t *recovered)
{
    H264Picture *p = avc_output_picture(picture);
    *poc = p->poc;
    *marker = (p->f->flags & AV_FRAME_FLAG_KEY) || p->mmco_reset;
    *ref = p->reference;
    *recovered = p->recovered;
    return true;
}
bool vvafo_delay_ref(uint64_t picture, uint64_t value)
{
    if (value)
        avc_output_picture(picture)->reference = DELAYED_PIC_REF;
    else
        avc_output_picture(picture)->reference &= ~DELAYED_PIC_REF;
    return true;
}
bool vvafo_next_poc(uint64_t job, uint64_t poc)
{
    avc_output_context(job)->next_outputed_poc = poc;
    return true;
}
bool vvafo_show(uint64_t job, uint64_t picture)
{
    avc_output_context(job)->next_output_pic = avc_output_picture(picture);
    return true;
}
bool vvafo_recovery(uint64_t job, uint64_t picture, uint64_t flags, uint64_t recovered)
{
    avc_output_context(job)->frame_recovered = flags;
    avc_output_picture(picture)->recovered = recovered;
    return true;
}
bool vvafo_corrupt(uint64_t picture)
{
    avc_output_picture(picture)->f->flags |= AV_FRAME_FLAG_CORRUPT;
    return true;
}

static int avc_output_frame_props(H264Context *h)
{
    uint64_t rc;
    av_assert0(vive_avc_frame_properties((uintptr_t)h, &rc));
    return (int)rc;
}

static int avc_output_select_frame(H264Context *h)
{
    uint64_t rc;
    av_assert0(vive_avc_frame_select((uintptr_t)h, &rc));
    return (int)rc;
}
