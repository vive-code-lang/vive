/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vxi_controls(uint64_t job, uint64_t *variable, uint64_t *interlaced, uint64_t *tff, uint64_t *desired)
{
    VXInput *i = input(job);
    *variable = i->x->avcintra_class < 0;
    *interlaced = i->x->params.b_interlaced;
    *tff = i->x->params.b_tff;
    *desired = !!(i->frame->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST);
    return true;
}

bool ff_vxi_aspect(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *num, uint64_t *den)
{
    VXInput *i = input(job);
    *w = i->x->params.vui.i_sar_width; *h = i->x->params.vui.i_sar_height;
    *num = i->ctx->sample_aspect_ratio.num; *den = i->ctx->sample_aspect_ratio.den;
    return true;
}

bool ff_vxi_buffer_rate(uint64_t job, uint64_t *size, uint64_t *max, uint64_t *bytes, uint64_t *rate)
{
    VXInput *i = input(job);
    *size = i->x->params.rc.i_vbv_buffer_size; *max = i->x->params.rc.i_vbv_max_bitrate;
    *bytes = i->ctx->rc_buffer_size; *rate = i->ctx->rc_max_rate;
    return true;
}

bool ff_vxi_bitrate(uint64_t job, uint64_t *abr, uint64_t *old, uint64_t *target)
{
    VXInput *i = input(job);
    *abr = i->x->params.rc.i_rc_method == X264_RC_ABR;
    *old = i->x->params.rc.i_bitrate;
    *target = i->ctx->bit_rate;
    return true;
}

bool ff_vxi_quality(uint64_t job, uint64_t *method, uint64_t *oldrf, uint64_t *rf, uint64_t *oldqp,
                    uint64_t *qp, uint64_t *oldmax, uint64_t *max)
{
    X264Context *x = input(job)->x;
    *method = x->params.rc.i_rc_method;
    *oldrf = AV_RN32(&x->params.rc.f_rf_constant); *rf = AV_RN32(&x->crf);
    *oldqp = x->params.rc.i_qp_constant; *qp = x->cqp;
    *oldmax = AV_RN32(&x->params.rc.f_rf_constant_max); *max = AV_RN32(&x->crf_max);
    return true;
}

bool ff_vxi_stereo(uint64_t job, uint64_t *present, uint64_t *kind, uint64_t *invert, uint64_t *old)
{
    VXInput *i = input(job);
    const AVFrameSideData *sd = av_frame_get_side_data(i->frame, AV_FRAME_DATA_STEREO3D);
    const AVStereo3D *stereo = sd ? (const AVStereo3D *)sd->data : NULL;
    *present = !!sd;
    *kind = sd ? stereo->type : 0;
    *invert = sd ? stereo->flags & AV_STEREO3D_FLAG_INVERT : 0;
    *old = i->x->params.i_frame_packing;
    return true;
}

bool ff_vxi_inverted(uint64_t job, uint64_t value)
{
    av_log(input(job)->ctx, AV_LOG_WARNING, "Ignoring unsupported inverted stereo value %d\n", (int)value);
    return true;
}

#define UPDATE(name, assignment) \
    bool ff_vxi_set_##name(uint64_t job) \
    { \
        VXInput *i = input(job); \
        x264_param_t *p = &i->x->params; \
        assignment; \
        x264_encoder_reconfig(i->x->enc, p); \
        return true; \
    }
UPDATE(order, p->b_tff = !!(i->frame->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST))
UPDATE(aspect, p->vui.i_sar_width = i->ctx->sample_aspect_ratio.num;
               p->vui.i_sar_height = i->ctx->sample_aspect_ratio.den)
UPDATE(buffer, p->rc.i_vbv_buffer_size = i->ctx->rc_buffer_size / 1000;
               p->rc.i_vbv_max_bitrate = i->ctx->rc_max_rate / 1000)
UPDATE(rate, p->rc.i_bitrate = i->ctx->bit_rate / 1000)
UPDATE(crf, p->rc.f_rf_constant = i->x->crf)
UPDATE(qp, p->rc.i_qp_constant = i->x->cqp)
UPDATE(maximum, p->rc.f_rf_constant_max = i->x->crf_max)
#undef UPDATE

bool ff_vxi_set_stereo(uint64_t job, uint64_t value)
{
    X264Context *x = input(job)->x;
    x->params.i_frame_packing = value;
    x264_encoder_reconfig(x->enc, &x->params);
    return true;
}
