/* SPDX-License-Identifier: LGPL-2.1-or-later */
static MPVPicture *rv34_output_picture(const ViveRV34Job *j, uint64_t source)
{
    const MpegEncContext *s = &j->r->s;
    return source == 0 ? s->cur_pic.ptr : source == 1 ? s->last_pic.ptr : s->next_pic.ptr;
}

bool ff_vive_rv34_driver_ref(uint64_t ctx, uint64_t source, uint64_t *status)
{
    ViveRV34Job *j = rv34_driver_job(ctx);
    *status = av_frame_ref(j->output, rv34_output_picture(j, source)->f);
    return true;
}

bool ff_vive_rv34_driver_unref_next(uint64_t ctx)
{
    ff_mpv_unref_picture(&rv34_driver_job(ctx)->r->s.next_pic);
    return true;
}

bool ff_vive_rv34_driver_got(uint64_t ctx, uint64_t value)
{
    *rv34_driver_job(ctx)->got = value;
    return true;
}

bool ff_vive_rv34_driver_export(uint64_t ctx, uint64_t source)
{
    ViveRV34Job *j = rv34_driver_job(ctx);
    MpegEncContext *s = &j->r->s;
    MPVPicture *p = rv34_output_picture(j, source);
    ff_print_debug_info(s, p, j->output);
    ff_mpv_export_qp_table(s, j->output, p, FF_MPV_QSCALE_TYPE_MPEG1);
    return true;
}

bool ff_vive_rv34_driver_end_er(uint64_t ctx)
{
    ff_er_frame_end(&rv34_driver_job(ctx)->r->s.er, NULL);
    return true;
}

bool ff_vive_rv34_driver_end_frame(uint64_t ctx)
{
    ff_mpv_frame_end(&rv34_driver_job(ctx)->r->s);
    return true;
}

bool ff_vive_rv34_driver_clear_left(uint64_t ctx)
{
    rv34_driver_job(ctx)->r->mb_num_left = 0;
    return true;
}

bool ff_vive_rv34_driver_size_check(uint64_t ctx, uint64_t w, uint64_t h, uint64_t *status)
{
    *status = av_image_check_size(w, h, 0, rv34_driver_job(ctx)->r->s.avctx);
    return true;
}

bool ff_vive_rv34_driver_sar(uint64_t ctx, uint64_t *n, uint64_t *d)
{
    AVRational sar = rv34_driver_job(ctx)->r->s.avctx->sample_aspect_ratio;
    *n = sar.num;
    *d = sar.den;
    return true;
}

bool ff_vive_rv34_driver_multiply(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t *num, uint64_t *den)
{
    AVRational v = av_mul_q((AVRational){ a, b }, (AVRational){ c, d });
    *num = v.num;
    *den = v.den;
    return true;
}

bool ff_vive_rv34_driver_set_size(uint64_t ctx, uint64_t w, uint64_t h, uint64_t n, uint64_t d, uint64_t *status)
{
    MpegEncContext *s = &rv34_driver_job(ctx)->r->s;
    s->avctx->sample_aspect_ratio = (AVRational){ n, d };
    s->width = w;
    s->height = h;
    *status = ff_set_dimensions(s->avctx, s->width, s->height);
    return true;
}

bool ff_vive_rv34_driver_resize(uint64_t ctx, uint64_t *status)
{
    *status = ff_mpv_common_frame_size_change(&rv34_driver_job(ctx)->r->s);
    return true;
}

bool ff_vive_rv34_driver_start_frame(uint64_t ctx, uint64_t type, uint64_t *status)
{
    MpegEncContext *s = &rv34_driver_job(ctx)->r->s;
    s->pict_type = type;
    *status = ff_mpv_frame_start(s, s->avctx);
    return true;
}

bool ff_vive_rv34_driver_start_er(uint64_t ctx)
{
    ff_mpeg_er_frame_start(&rv34_driver_job(ctx)->r->s);
    return true;
}

bool ff_vive_rv34_driver_scratch(uint64_t ctx, uint64_t *present, uint64_t *pitch, uint64_t *uv)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    *present = !!r->tmp_b_block_base;
    *pitch = r->s.linesize;
    *uv = r->s.uvlinesize;
    return true;
}

bool ff_vive_rv34_driver_scratch_alloc(uint64_t ctx, uint64_t size, uint64_t *success)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->tmp_b_block_base = av_malloc(size);
    *success = !!r->tmp_b_block_base;
    return true;
}

bool ff_vive_rv34_driver_scratch_plane(uint64_t ctx, uint64_t chroma, uint64_t index, uint64_t offset)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    uint8_t **planes = chroma ? r->tmp_b_block_uv : r->tmp_b_block_y;
    planes[index] = r->tmp_b_block_base + offset;
    return true;
}

bool ff_vive_rv34_driver_clock(uint64_t ctx, uint64_t *last, uint64_t *next)
{
    const RV34DecContext *r = rv34_driver_job(ctx)->r;
    *last = r->last_pts;
    *next = r->next_pts;
    return true;
}

bool ff_vive_rv34_driver_reference_time(uint64_t ctx, uint64_t current, uint64_t previous)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->cur_pts = r->next_pts = current;
    r->last_pts = previous;
    return true;
}

bool ff_vive_rv34_driver_bidir_time(uint64_t ctx, uint64_t current, uint64_t mw1, uint64_t mw2,
                                    uint64_t w1, uint64_t w2, uint64_t scaled)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->cur_pts = current;
    r->mv_weight1 = mw1;
    r->mv_weight2 = mw2;
    r->weight1 = w1;
    r->weight2 = w2;
    r->scaled_weight = scaled;
    return true;
}

bool ff_vive_rv34_driver_ready(uint64_t ctx)
{
    MpegEncContext *s = &rv34_driver_job(ctx)->r->s;
    s->mb_x = s->mb_y = 0;
    ff_thread_finish_setup(s->avctx);
    return true;
}

bool ff_vive_rv34_driver_previous_start(uint64_t ctx, uint64_t *index)
{
    *index = rv34_driver_job(ctx)->r->si.start;
    return true;
}

bool ff_vive_rv34_driver_window(uint64_t ctx, uint64_t end, uint64_t left)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->si.end = end;
    r->mb_num_left = left;
    return true;
}

bool ff_vive_rv34_driver_end(uint64_t ctx, uint64_t end)
{
    rv34_driver_job(ctx)->r->si.end = end;
    return true;
}
