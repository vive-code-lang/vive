/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SnowEncoding {
    AVCodecContext *av;
    SnowEncContext *enc;
    const AVFrame *input;
    AVPacket *packet;
    int *got;
    uint8_t header_model[sizeof(((SnowContext *)0)->header_state)];
    uint8_t block_model[sizeof(((SnowContext *)0)->block_state)];
} SnowEncoding;

static SnowEncoding *vsef_job(uint64_t h) { return (SnowEncoding *)(uintptr_t)h; }
static SnowContext *vsef_s(uint64_t h) { return &vsef_job(h)->enc->com; }
static MPVEncContext *vsef_m(uint64_t h) { return &vsef_job(h)->enc->m.s; }

bool vsef_facts(uint64_t h, uint64_t *w, uint64_t *height, uint64_t *hs, uint64_t *vs, uint64_t *planes,
                uint64_t *bw, uint64_t *bh, uint64_t *num, uint64_t *gop, uint64_t *flags, uint64_t *rc, uint64_t *threshold)
{
    SnowEncoding *j = vsef_job(h); SnowContext *s = vsef_s(h);
    int f = j->av->flags;
    *w = j->av->width; *height = j->av->height; *hs = s->chroma_h_shift; *vs = s->chroma_v_shift;
    *planes = s->nb_planes; *bw = s->b_width; *bh = s->b_height; *num = j->av->frame_num; *gop = j->av->gop_size;
    *flags = !!(f & AV_CODEC_FLAG_QSCALE) | (!!(f & AV_CODEC_FLAG_PASS2) << 1) | (!!(f & AV_CODEC_FLAG_PSNR) << 2) |
             (!!(f & AV_CODEC_FLAG_PASS1) << 3) | (!!(f & AV_CODEC_FLAG_RECON_FRAME) << 4);
    *rc = j->enc->pass1_rc; *threshold = j->enc->scenechange_threshold;
    return true;
}
bool vsef_packet(uint64_t h, uint64_t bytes, uint64_t *result)
{
    SnowEncoding *j = vsef_job(h); *result = ff_alloc_packet(j->av,j->packet,bytes); return true;
}
bool vsef_coder(uint64_t h, uint64_t table)
{
    SnowEncoding *j = vsef_job(h); RangeCoder *c = &vsef_s(h)->c;
    ff_init_range_encoder(c, j->packet->data, j->packet->size);
    if (table) ff_build_rac_states(c, (1LL << 32) / 20, 256 - 8);
    return true;
}
bool vsef_input(uint64_t h, uint64_t p, uint64_t y, uint64_t w)
{
    SnowEncoding *j = vsef_job(h); AVFrame *f = vsef_s(h)->input_picture;
    memcpy(f->data[p] + (ptrdiff_t)y*f->linesize[p], j->input->data[p] + (ptrdiff_t)y*j->input->linesize[p], w);
    return true;
}
bool vsef_edges(uint64_t h, uint64_t p, uint64_t input, uint64_t w, uint64_t height, uint64_t ew, uint64_t eh)
{
    SnowEncoding *j = vsef_job(h); SnowContext *s = vsef_s(h);
    AVFrame *f = input ? s->input_picture : s->current_picture;
    j->enc->mpvencdsp.draw_edges(f->data[p], f->linesize[p], w, height, ew, eh, EDGE_TOP | EDGE_BOTTOM);
    return true;
}
bool vsef_source(uint64_t h, uint64_t *q, uint64_t *kind, uint64_t *planes)
{
    SnowEncoding *j = vsef_job(h); SnowContext *s = vsef_s(h); AVFrame *pic = s->input_picture;
    pic->pict_type = j->input->pict_type; *q = pic->quality = j->input->quality;
    vsef_m(h)->picture_number = j->av->frame_num;
    *kind = j->av->flags & AV_CODEC_FLAG_PASS2 ? j->enc->m.rc_context.entry[j->av->frame_num].new_pict_type : 0;
    *planes = s->current_picture->data[0] ? (s->current_picture->data[2] ? 3 : 1) : 0;
    return true;
}
bool vsef_quality(uint64_t h, uint64_t q) { vsef_s(h)->input_picture->quality = (int)q; return true; }
bool vsef_type(uint64_t h, uint64_t kind)
{
    SnowContext *s = vsef_s(h); vsef_m(h)->c.pict_type = s->input_picture->pict_type = kind;
    s->keyframe = kind == AV_PICTURE_TYPE_I; return true;
}
bool vsef_estimate(uint64_t h, uint64_t dry, uint64_t *r)
{ *r = (int)ff_rate_estimate_qscale(&vsef_job(h)->enc->m, dry); return true; }
bool vsef_qlog(uint64_t h, uint64_t read, uint64_t q, uint64_t *result)
{ SnowContext *s = vsef_s(h); if (!read) s->qlog = (int)q; *result = s->qlog; return true; }
bool vsef_logarithm(uint64_t q, uint64_t *result) { *result = qscale2qlog((int)q); return true; }
bool vsef_lambda(uint64_t h, uint64_t value) { vsef_job(h)->enc->lambda = (int)value; return true; }
bool vsef_rotate(uint64_t h, uint64_t *result)
{
    SnowEncoding *j = vsef_job(h); SnowContext *s = vsef_s(h); MPVEncContext *mpv = vsef_m(h);
    ff_snow_frames_prepare(s); int ret = get_encode_buffer(s, s->current_picture); *result = ret;
    if (ret >= 0) {
        mpv->c.cur_pic.ptr = &j->enc->cur_pic; mpv->c.cur_pic.ptr->f = s->current_picture;
        mpv->c.cur_pic.ptr->f->pts = j->input->pts;
    }
    return true;
}
bool vsef_motion_q(uint64_t h, uint64_t *lambda, uint64_t *shift, uint64_t *scale)
{ *lambda = vsef_job(h)->enc->lambda; *shift = FF_LAMBDA_SHIFT; *scale = FF_LAMBDA_SCALE; return true; }
bool vsef_motion(uint64_t h, uint64_t width, uint64_t height, uint64_t mbw, uint64_t mbh, uint64_t q, uint64_t q2)
{
    SnowEncoding *j = vsef_job(h); SnowEncContext *enc = j->enc; SnowContext *s = &enc->com; MPVEncContext *m = &enc->m.s;
    av_assert0(s->current_picture->data[0]); av_assert0(s->last_picture[0]->data[0]);
    m->c.avctx = s->avctx; m->c.last_pic.ptr = &enc->last_pic; m->c.last_pic.ptr->f = s->last_picture[0]; m->new_pic = s->input_picture;
    m->c.linesize = s->current_picture->linesize[0]; m->c.uvlinesize = s->current_picture->linesize[1];
    m->c.width = width; m->c.height = height; m->c.mb_width = mbw; m->c.mb_height = mbh; m->c.mb_stride = mbw + 1; m->c.b8_stride = 2*mbw + 1;
    m->f_code = 1; m->c.pict_type = s->input_picture->pict_type; m->me.motion_est = enc->motion_est; m->me.dia_size = j->av->dia_size;
    m->c.quarter_sample = !!(j->av->flags & AV_CODEC_FLAG_QPEL); m->c.out_format = FMT_H263; m->me.unrestricted_mv = 1;
    m->lambda = enc->lambda; m->c.qscale = q; enc->lambda2 = m->lambda2 = q2;
    m->c.qdsp = enc->qdsp; m->c.hdsp = s->hdsp; ff_me_init_pic(m); s->hdsp = m->c.hdsp; return true;
}
bool vsef_models(uint64_t h, uint64_t save)
{
    SnowEncoding *j = vsef_job(h); SnowContext *s = vsef_s(h);
    if (save) {
        memcpy(j->header_model, s->header_state, sizeof(j->header_model)); memcpy(j->block_model, s->block_state, sizeof(j->block_model));
    } else {
        memcpy(s->header_state, j->header_model, sizeof(j->header_model)); memcpy(s->block_state, j->block_model, sizeof(j->block_model));
    }
    return true;
}
bool vsef_levels(uint64_t h, uint64_t n, uint64_t kind, uint64_t bias, uint64_t *before)
{
    SnowContext *s = vsef_s(h); s->spatial_decomposition_count = n; vsef_m(h)->c.pict_type = kind;
    s->qbias = bias; ff_snow_common_init_after_header(s->avctx); *before = s->last_spatial_decomposition_count; return true;
}
bool vsef_resolution(uint64_t h, uint64_t *result)
{ vsef_s(h)->spatial_decomposition_count = 0; av_log(vsef_job(h)->av, AV_LOG_ERROR, "Resolution too low\n"); *result = AVERROR(EINVAL); return true; }
bool vsef_weight(uint64_t h, uint64_t p) { SnowContext *s = vsef_s(h); calculate_visual_weight(s, &s->plane[p]); return true; }
bool vsef_header(uint64_t h) { encode_header(vsef_s(h)); return true; }
bool vsef_blocks(uint64_t h, uint64_t search) { encode_blocks(vsef_job(h)->enc, search); return true; }
bool vsef_bits(uint64_t h, uint64_t *bytes, uint64_t *misc, uint64_t *mv, uint64_t *total)
{
    SnowEncContext *enc = vsef_job(h)->enc; RangeCoder *c = &enc->com.c;
    *bytes = c->bytestream - c->bytestream_start; *misc = enc->m.s.misc_bits; *mv = enc->m.s.mv_bits; *total = enc->m.total_bits;
    return true;
}
bool vsef_mark_bits(uint64_t h, uint64_t kind, uint64_t value)
{ MPVEncContext *m = vsef_m(h); if (kind) m->mv_bits = (int)value; else m->misc_bits = (int)value; return true; }
bool vsef_shape(uint64_t h, uint64_t p, uint64_t *w, uint64_t *height, uint64_t *input, uint64_t *memc, uint64_t *wire)
{
    SnowEncoding *j = vsef_job(h); Plane *pl = &vsef_s(h)->plane[p]; *w = pl->width; *height = pl->height;
    *input = j->input->data[p] != NULL; *memc = j->enc->memc_only; *wire = j->enc->no_bitstream; return true;
}
bool vsef_row(uint64_t h, uint64_t p, uint64_t y, uint64_t w, uint64_t op, uint64_t *error)
{
    SnowEncoding *j = vsef_job(h); SnowContext *s = vsef_s(h);
    const uint8_t *src = j->input->data[p] + (ptrdiff_t)y*j->input->linesize[p];
    uint8_t *out = s->current_picture->data[p] + (ptrdiff_t)y*s->current_picture->linesize[p]; *error = 0;
    if (!op) return vive_snow_load_row(src, w, (uint8_t *)(s->spatial_idwt_buffer + y*w), 2*w, w, HAVE_BIGENDIAN);
    if (op == 2) return vive_snow_square_error(src,w,out,w,w,error);
    memcpy(out,src,w); return true;
}
bool vsef_whole_plane(uint64_t h, uint64_t p, uint64_t w, uint64_t height, uint64_t op)
{
    SnowContext *s = vsef_s(h); size_t n = w*height; uint8_t *residual = (uint8_t *)s->spatial_idwt_buffer;
    if (op < 2) return vive_snow_forward_samples(residual,n*2,(uint8_t *)s->spatial_dwt_buffer,n*4,n,op,HAVE_BIGENDIAN);
    if (op == 2) return vive_snow_restore_samples(residual,n*2,n,HAVE_BIGENDIAN);
    memset(residual,0,n*2); return true;
}
bool vsef_predict(uint64_t h, uint64_t p, uint64_t add)
{ SnowContext *s = vsef_s(h); ff_vive_snow_predict_plane(s, s->spatial_idwt_buffer, p, add); return true; }
bool vsef_transform(uint64_t h, uint64_t p, uint64_t inverse)
{
    SnowContext *s = vsef_s(h); Plane *pl = &s->plane[p];
    if (inverse) ff_spatial_idwt(s->spatial_idwt_buffer,s->temp_idwt_buffer,pl->width,pl->height,pl->width,s->spatial_decomposition_type,s->spatial_decomposition_count);
    else ff_spatial_dwt(s->spatial_dwt_buffer,s->temp_dwt_buffer,pl->width,pl->height,pl->width,s->spatial_decomposition_type,s->spatial_decomposition_count);
    return true;
}
bool vsef_scene(uint64_t h, uint64_t *value) { *value = vsef_m(h)->me.scene_change_score; return true; }
bool vsef_keyflag(uint64_t h) { vsef_s(h)->current_picture->flags |= AV_FRAME_FLAG_KEY; return true; }
bool vsef_end_simd(uint64_t h) { emms_c(); return true; }
bool vsef_rate(uint64_t h, uint64_t *delta)
{ *delta = ratecontrol_1pass(vsef_job(h)->enc, vsef_s(h)->input_picture); return true; }
bool vsef_band(uint64_t h, uint64_t p, uint64_t l, uint64_t o, uint64_t op)
{
    SnowContext *s = vsef_s(h); SubBand *b = &s->plane[p].band[l][o];
    switch (op) {
    case 0: quantize(s,b,b->ibuf,b->buf,b->stride,s->qbias); break;
    case 1: case 2: decorrelate(s,b,b->ibuf,b->stride,op == 2,0); break;
    case 3: encode_subband(s,b,b->ibuf,b->parent ? b->parent->ibuf : NULL,b->stride,o); /* fall through */
    case 6: av_assert0(!b->parent || b->parent->stride == b->stride*2); break;
    case 4: dequantize(s,b,b->ibuf,b->stride); break;
    case 5: correlate(s,b,b->ibuf,b->stride,1,0); break;
    }
    return true;
}
bool vsef_error(uint64_t h, uint64_t p, uint64_t error)
{ SnowEncoding *j = vsef_job(h); j->av->error[p] += error; j->enc->encoding_error[p] = error; return true; }
bool vsef_stats(uint64_t h, uint64_t op, uint64_t bits, uint64_t texture, uint64_t total)
{
    SnowEncoding *j = vsef_job(h); SnowContext *s = vsef_s(h); SnowEncContext *enc = j->enc; AVFrame *pic = s->input_picture;
    switch (op) {
    case 0:
        update_last_header_values(s); av_frame_unref(s->last_picture[s->max_ref_frames - 1]);
        s->current_picture->pict_type = pic->pict_type; s->current_picture->quality = pic->quality;
        enc->m.frame_bits = (int)bits; enc->m.s.p_tex_bits = (int)texture; enc->m.total_bits = total;
        enc->cur_pic.display_picture_number = enc->cur_pic.coded_picture_number = j->av->frame_num;
        enc->cur_pic.f->quality = pic->quality; break;
    case 1: ff_write_pass1_stats(&enc->m); break;
    case 2:
        enc->m.last_pict_type = enc->m.s.c.pict_type;
        ff_encode_add_stats_side_data(j->packet,s->current_picture->quality,enc->encoding_error,
                                      (j->av->flags & AV_CODEC_FLAG_PSNR) ? SNOW_MAX_PLANES : 0,s->current_picture->pict_type);
        break;
    case 3: av_frame_replace(j->av->internal->recon_frame,s->current_picture); break;
    }
    return true;
}
bool vsef_finish_packet(uint64_t h)
{
    SnowEncoding *j = vsef_job(h); SnowContext *s = vsef_s(h);
    j->packet->size = ff_rac_terminate(&s->c,0);
    if (s->current_picture->flags & AV_FRAME_FLAG_KEY) j->packet->flags |= AV_PKT_FLAG_KEY;
    *j->got = 1; return true;
}
static int encode_frame(AVCodecContext *av, AVPacket *pkt, const AVFrame *src, int *got)
{
    SnowEncoding job;
    job.av = av; job.enc = av->priv_data; job.input = src; job.packet = pkt; job.got = got;
    uint64_t result;
    return vive_snow_encode_picture((uintptr_t)&job, FF_INPUT_BUFFER_MIN_SIZE, EDGE_WIDTH, FF_QP2LAMBDA,
                                    AV_PICTURE_TYPE_I, AV_PICTURE_TYPE_P, &result) ? (int)result : AVERROR_BUG;
}
