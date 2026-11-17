/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "output_api.h"
typedef struct AVCOutput {
    H264Context *h;
    AVFrame *dst;
    int *got;
    AVPacket *packet;
    uint8_t *to[4];
    const uint8_t *from[4];
    int pitch[4];
} AVCOutput;
static AVCOutput *vdco_job(uint64_t h) { return (AVCOutput *)(uintptr_t)h; }
static H264Picture *vdco_pic(uint64_t p) { return (H264Picture *)(uintptr_t)p; }
static AVVideoEncParams *vdco_par(uint64_t p) { return (AVVideoEncParams *)(uintptr_t)p; }
bool vdco_quant_info(uint64_t raw, uint64_t *w, uint64_t *h, uint64_t *stride, uint64_t *qp,
                     uint64_t *u, uint64_t *v)
{
    H264Picture *p = vdco_pic(raw);
    *w = p->mb_width; *h = p->mb_height; *stride = p->mb_stride; *qp = (uint32_t)p->pps->init_qp;
    *u = (uint32_t)p->pps->chroma_qp_index_offset[0]; *v = (uint32_t)p->pps->chroma_qp_index_offset[1];
    return true;
}
bool vdco_allocate_params(uint64_t job, uint64_t count, uint64_t *params)
{
    *params = (uintptr_t)av_video_enc_params_create_side_data(vdco_job(job)->dst, AV_VIDEO_ENC_PARAMS_H264, count);
    return true;
}
bool vdco_quant_header(uint64_t raw, uint64_t qp, uint64_t u, uint64_t v)
{
    AVVideoEncParams *p = vdco_par(raw);
    p->qp = (int32_t)qp;
    p->delta_qp[1][0] = p->delta_qp[1][1] = (int32_t)u;
    p->delta_qp[2][0] = p->delta_qp[2][1] = (int32_t)v;
    return true;
}
bool vdco_scale_at(uint64_t pic, uint64_t i, uint64_t *q)
{
    *q = (uint32_t)(int32_t)vdco_pic(pic)->qscale_table[i];
    return true;
}
bool vdco_block(uint64_t raw, uint64_t i, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t delta)
{
    AVVideoBlockParams *b = av_video_enc_params_block(vdco_par(raw), i);
    b->src_x = x; b->src_y = y; b->w = w; b->h = h; b->delta_qp = (int32_t)delta;
    return true;
}
bool vdco_frame_info(uint64_t raw, uint64_t *grain, uint64_t *errors, uint64_t *recovery,
                     uint64_t *gray, uint64_t *top, uint64_t *bottom)
{
    H264Picture *p = vdco_pic(raw);
    *grain = p->needs_fg; *errors = p->decode_error_flags != NULL;
    *recovery = (uint32_t)p->sei_recovery_frame_cnt; *gray = p->gray;
    *top = (uint32_t)p->field_poc[0]; *bottom = (uint32_t)p->field_poc[1];
    return true;
}
bool vdco_frame_ref(uint64_t job, uint64_t pic, uint64_t grain, uint64_t *status)
{
    H264Picture *p = vdco_pic(pic);
    *status = (uint32_t)av_frame_ref(vdco_job(job)->dst, grain ? p->f_grain : p->f);
    return true;
}
bool vdco_copy_props(uint64_t job, uint64_t pic, uint64_t *status)
{
    *status = (uint32_t)av_frame_copy_props(vdco_job(job)->dst, vdco_pic(pic)->f);
    return true;
}
bool vdco_merge_errors(uint64_t job, uint64_t pic)
{
    vdco_job(job)->dst->decode_error_flags |= atomic_load_explicit(vdco_pic(pic)->decode_error_flags, memory_order_relaxed);
    return true;
}
bool vdco_set_stereo(uint64_t job)
{
    AVCOutput *j = vdco_job(job);
    av_dict_set(&j->dst->metadata, "stereo_mode", ff_h264_sei_stereo_mode(&j->h->sei.common.frame_packing), 0);
    return true;
}
bool vdco_set_key(uint64_t job) { vdco_job(job)->dst->flags |= AV_FRAME_FLAG_KEY; return true; }
bool vdco_output_flags(uint64_t job, uint64_t *enc, uint64_t *film, uint64_t *corrupt, uint64_t *all,
                       uint64_t *skip, uint64_t *nongray, uint64_t *hardware, uint64_t *debug)
{
    H264Context *h = vdco_job(job)->h;
    AVCodecContext *av = h->avctx;
    *enc = av->export_side_data & AV_CODEC_EXPORT_DATA_VIDEO_ENC_PARAMS;
    *film = av->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN;
    *corrupt = av->flags & AV_CODEC_FLAG_OUTPUT_CORRUPT; *all = av->flags2 & AV_CODEC_FLAG2_SHOW_ALL;
    *skip = (uint32_t)h->skip_gray; *nongray = h->non_gray;
    *hardware = av->hwaccel != NULL; *debug = CONFIG_MPEGVIDEODEC;
    return true;
}
bool vdco_release_frame(uint64_t job) { av_frame_unref(vdco_job(job)->dst); return true; }
bool vdco_remove_grain(uint64_t job)
{
    av_frame_remove_side_data(vdco_job(job)->dst, AV_FRAME_DATA_FILM_GRAIN_PARAMS);
    return true;
}
bool vdco_picture_recovered(uint64_t p, uint64_t *r) { *r = vdco_pic(p)->recovered; return true; }
bool vdco_field_message(uint64_t job, uint64_t field)
{
    av_log(vdco_job(job)->h->avctx, AV_LOG_DEBUG, "Duplicating field %d to fill missing\n", (int)field);
    return true;
}
bool vdco_field_extent(uint64_t pic, uint64_t plane, uint64_t *pitch, uint64_t *height)
{
    AVFrame *f = vdco_pic(pic)->f;
    *pitch = (uint32_t)f->linesize[plane]; *height = f->height;
    return true;
}
bool vdco_field_plane(uint64_t job, uint64_t pic, uint64_t p, uint64_t from, uint64_t to, uint64_t pitch)
{
    AVCOutput *j = vdco_job(job);
    uint8_t *data = vdco_pic(pic)->f->data[p];
    j->from[p] = data + (int32_t)from; j->to[p] = data + (int32_t)to;
    j->pitch[p] = (int32_t)pitch;
    return true;
}
bool vdco_copy_image(uint64_t job, uint64_t pic, uint64_t height)
{
    AVCOutput *j = vdco_job(job);
    AVFrame *f = vdco_pic(pic)->f;
    av_image_copy(j->to, j->pitch, j->from, j->pitch, f->format, f->width, height);
    return true;
}
bool vdco_report_frame(uint64_t job, uint64_t pic)
{
#if CONFIG_MPEGVIDEODEC
    AVCOutput *j = vdco_job(job);
    H264Picture *p = vdco_pic(pic);
    ff_print_debug_info2(j->h->avctx, j->dst, p->mb_type, p->qscale_table, p->motion_val,
                         p->mb_width, p->mb_height, p->mb_stride, 1);
#endif
    return true;
}
bool vdco_did_output(uint64_t job) { *vdco_job(job)->got = 1; return true; }
bool vdco_got_frame(uint64_t job, uint64_t *got) { *got = *vdco_job(job)->got; return true; }
bool vdco_start_drain(uint64_t job)
{
    H264Context *h = vdco_job(job)->h;
    h->cur_pic_ptr = NULL; h->first_field = 0; return true;
}
bool vdco_queue_picture(uint64_t job, uint64_t i, uint64_t *pic)
{
    *pic = (uintptr_t)vdco_job(job)->h->delayed_pic[i]; return true;
}
bool vdco_write_queue(uint64_t job, uint64_t i, uint64_t pic)
{
    vdco_job(job)->h->delayed_pic[i] = vdco_pic(pic); return true;
}
bool vdco_queue_info(uint64_t pic, uint64_t *key, uint64_t *reset, uint64_t *poc)
{
    H264Picture *p = vdco_pic(pic);
    *key = p->f->flags & AV_FRAME_FLAG_KEY; *reset = p->mmco_reset; *poc = (uint32_t)p->poc;
    return true;
}
bool vdco_recovery_state(uint64_t job, uint64_t pic, uint64_t *frame, uint64_t *recovered, uint64_t *ref)
{
    *frame = vdco_job(job)->h->frame_recovered;
    *recovered = vdco_pic(pic)->recovered; *ref = vdco_pic(pic)->reference;
    return true;
}
bool vdco_set_recovery(uint64_t job, uint64_t pic, uint64_t frame, uint64_t recovered, uint64_t ref)
{
    vdco_job(job)->h->frame_recovered = frame;
    vdco_pic(pic)->recovered = recovered; vdco_pic(pic)->reference = ref;
    return true;
}
