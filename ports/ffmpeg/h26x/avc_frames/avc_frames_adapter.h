/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_FRAMES_LOCAL
#include VIVE_AVC_FRAMES_LOCAL
#else
#include <vive_avc_frames.h>
#endif
#include <avc_frames_storage.h>

bool vvaff_dpb_count(uint64_t job, uint64_t *size)
{
    *size = FF_ARRAY_ELEMS(avc_store(job)->h->DPB);
    return true;
}
bool vvaff_dpb(uint64_t job, uint64_t i, uint64_t *live, uint64_t *ref, uint64_t *current)
{
    H264Context *h = avc_store(job)->h;
    H264Picture *p = &h->DPB[i];
    *live = p->f->buf[0] != NULL;
    *ref = p->reference;
    *current = p == h->cur_pic_ptr;
    return true;
}
bool vvaff_release(uint64_t job, uint64_t i)
{
    ff_h264_unref_picture(&avc_store(job)->h->DPB[i]);
    return true;
}
bool vvaff_admissible(uint64_t job, uint64_t *yes)
{
    *yes = ff_thread_can_start_frame(avc_store(job)->h->avctx);
    return true;
}
bool vvaff_fail_start(uint64_t job, uint64_t reason, uint64_t *code)
{
    AVCodecContext *c = avc_store(job)->h->avctx;
    if (reason) {
        av_log(c, AV_LOG_ERROR, "no frame buffer available\n");
        *code = AVERROR_INVALIDDATA;
    } else {
        av_log(c, AV_LOG_ERROR, "Attempt to start a frame outside SETUP state\n");
        *code = AVERROR_BUG;
    }
    return true;
}
bool vvaff_clear_current(uint64_t job) { avc_store(job)->h->cur_pic_ptr = NULL; return true; }
bool vvaff_slot(uint64_t job, uint64_t index)
{
    AvcFrameStore *s = avc_store(job);
    s->picture = &s->h->DPB[index];
    return true;
}
bool vvaff_start_inputs(uint64_t job, uint64_t *drop, uint64_t *structure, uint64_t *frame,
                        uint64_t *grain, uint64_t *hardware, uint64_t *exported, uint64_t *high)
{
    H264Context *h = avc_store(job)->h;
    *drop = h->droppable;
    *structure = h->picture_structure;
    *frame = h->poc.frame_num;
    *grain = h->sei.common.film_grain_characteristics && h->sei.common.film_grain_characteristics->present;
    *hardware = h->avctx->hwaccel != NULL;
    *exported = !!(h->avctx->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN);
    *high = h->pixel_shift;
    return true;
}
bool vvaff_set_picture(uint64_t job, uint64_t ref, uint64_t field, uint64_t frame, uint64_t grain)
{
    AvcFrameStore *s = avc_store(job);
    H264Context *h = s->h;
    H264Picture *p = s->picture;
    p->reference = ref;
    p->field_picture = field;
    p->frame_num = frame;
    p->f->flags &= ~AV_FRAME_FLAG_KEY;
    p->mmco_reset = p->recovered = p->invalid_gap = 0;
    p->sei_recovery_frame_cnt = h->sei.recovery_point.recovery_frame_cnt;
    p->f->pict_type = h->slice_ctx[0].slice_type;
    p->f->crop_left = h->crop_left;
    p->f->crop_right = h->crop_right;
    p->f->crop_top = h->crop_top;
    p->f->crop_bottom = h->crop_bottom;
    p->needs_fg = grain;
    return true;
}
bool vvaff_reset_buffers(uint64_t job, uint64_t *result)
{
    AvcFrameStore *s = avc_store(job);
    H264Context *h = s->h;
    h->cur_pic_ptr = s->picture;
    ff_h264_unref_picture(&h->cur_pic);
    if (CONFIG_ERROR_RESILIENCE)
        ff_h264_set_erpic(&h->er.cur_pic, NULL);
    *result = ff_h264_ref_picture(&h->cur_pic, h->cur_pic_ptr);
    return true;
}
bool vvaff_layout(uint64_t job, uint64_t *contexts, uint64_t *y, uint64_t *uv, uint64_t *er)
{
    AvcFrameStore *s = avc_store(job);
    *contexts = s->h->nb_slice_ctx;
    *y = s->picture->f->linesize[0];
    *uv = s->picture->f->linesize[1];
    *er = CONFIG_ERROR_RESILIENCE && s->h->enable_er;
    return true;
}
bool vvaff_slice_pitch(uint64_t job, uint64_t i, uint64_t y, uint64_t uv)
{
    H264SliceContext *sl = &avc_store(job)->h->slice_ctx[i];
    sl->linesize = y;
    sl->uvlinesize = uv;
    return true;
}
bool vvaff_error_frame(uint64_t job)
{
    H264Context *h = avc_store(job)->h;
    if (CONFIG_ERROR_RESILIENCE) {
        ff_er_frame_start(&h->er);
        ff_h264_set_erpic(&h->er.last_pic, NULL);
        ff_h264_set_erpic(&h->er.next_pic, NULL);
    }
    return true;
}
bool vvaff_put_offset(uint64_t job, uint64_t i, uint64_t y, uint64_t yf, uint64_t uv, uint64_t uvf)
{
    H264Context *h = avc_store(job)->h;
    h->block_offset[i] = y;
    h->block_offset[48 + i] = yf;
    h->block_offset[16 + i] = h->block_offset[32 + i] = uv;
    h->block_offset[64 + i] = h->block_offset[80 + i] = uvf;
    return true;
}
bool vvaff_final_inputs(uint64_t job, uint64_t *mbaff, uint64_t *structure, uint64_t *build)
{
    H264Context *h = avc_store(job)->h;
    *mbaff = h->ps.sps->mb_aff;
    *structure = h->picture_structure;
    *build = h->sei.common.unregistered.x264_build;
    return true;
}
bool vvaff_final_picture(uint64_t job, uint64_t mbaff)
{
    AvcFrameStore *s = avc_store(job);
    s->picture->reference = 0;
    s->picture->field_poc[0] = s->picture->field_poc[1] = INT_MAX;
    s->h->next_output_pic = NULL;
    s->h->postpone_filter = 0;
    s->h->mb_aff_frame = mbaff;
    assert(!s->picture->long_ref);
    return true;
}
bool vvaff_encoder(uint64_t job, uint64_t build) { avc_store(job)->h->x264_build = build; return true; }

static void release_unused_pictures(H264Context *h, int remove)
{
    AvcFrameStore s = { .h = h };
    av_assert0(vive_avc_frame_release((uintptr_t)&s, remove));
}
static int avc_start_picture(H264Context *h)
{
    AvcFrameStore s = { .h = h };
    uint64_t rc;
    av_assert0(vive_avc_frame_start((uintptr_t)&s, &rc));
    return (int)rc;
}
