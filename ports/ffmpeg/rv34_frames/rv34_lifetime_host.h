/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_rv34_driver_free(uint64_t ctx)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    av_freep(&r->intra_types_hist);
    r->intra_types = NULL;
    av_freep(&r->tmp_b_block_base);
    av_freep(&r->mb_type);
    av_freep(&r->cbp_luma);
    av_freep(&r->cbp_chroma);
    av_freep(&r->deblock_coefs);
    return true;
}

bool ff_vive_rv34_driver_alloc(uint64_t ctx, uint64_t stride, uint64_t entries, uint64_t history,
                               uint64_t *ok)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->intra_types_stride = stride;
    r->cbp_chroma = av_mallocz(entries * sizeof(*r->cbp_chroma));
    r->cbp_luma = av_mallocz(entries * sizeof(*r->cbp_luma));
    r->deblock_coefs = av_mallocz(entries * sizeof(*r->deblock_coefs));
    r->intra_types_hist = av_malloc(history * sizeof(*r->intra_types_hist));
    r->mb_type = av_mallocz(entries * sizeof(*r->mb_type));
    *ok = r->cbp_chroma && r->cbp_luma && r->deblock_coefs && r->intra_types_hist && r->mb_type;
    return true;
}

bool ff_vive_rv34_driver_history_base(uint64_t ctx, uint64_t offset)
{
    RV34DecContext *r = rv34_driver_job(ctx)->r;
    r->intra_types = r->intra_types_hist + offset;
    return true;
}

bool ff_vive_rv34_driver_reinit(uint64_t ctx)
{
    rv34_driver_job(ctx)->r->s.context_reinit = 1;
    return true;
}

bool ff_vive_rv34_driver_init_mpv(uint64_t ctx, uint64_t *status)
{
    ViveRV34Job *j = rv34_driver_job(ctx);
    *status = ff_mpv_decode_init(&j->r->s, j->av);
    return true;
}

bool ff_vive_rv34_driver_format(uint64_t ctx)
{
    ViveRV34Job *j = rv34_driver_job(ctx);
    j->r->s.out_format = FMT_H263;
    j->av->pix_fmt = AV_PIX_FMT_YUV420P;
    j->av->has_b_frames = 1;
    j->r->s.low_delay = 0;
    return true;
}

bool ff_vive_rv34_driver_common(uint64_t ctx, uint64_t *status)
{
    *status = ff_mpv_common_init(&rv34_driver_job(ctx)->r->s);
    return true;
}

bool ff_vive_rv34_driver_predictors(uint64_t ctx)
{
    ff_h264_pred_init(&rv34_driver_job(ctx)->r->h, AV_CODEC_ID_RV40, 8, 1);
    return true;
}

bool ff_vive_rv34_driver_codes(uint64_t ctx)
{
    static AVOnce initialized = AV_ONCE_INIT;
    ff_thread_once(&initialized, rv34_init_tables);
    return true;
}

bool ff_vive_rv34_driver_close_mpv(uint64_t ctx, uint64_t *status)
{
    *status = ff_mpv_decode_close(rv34_driver_job(ctx)->av);
    return true;
}

bool ff_vive_rv34_driver_copy_mpv(uint64_t ctx, uint64_t *status)
{
    ViveRV34Job *j = rv34_driver_job(ctx);
    *status = ff_mpeg_update_thread_context(j->av, j->from);
    return true;
}

bool ff_vive_rv34_driver_copy_clock(uint64_t ctx)
{
    ViveRV34Job *j = rv34_driver_job(ctx);
    RV34DecContext *r = j->r;
    const RV34DecContext *from = j->from->priv_data;
    r->cur_pts = from->cur_pts;
    r->last_pts = from->last_pts;
    r->next_pts = from->next_pts;
    r->si = (SliceInfo){ 0 };
    return true;
}
