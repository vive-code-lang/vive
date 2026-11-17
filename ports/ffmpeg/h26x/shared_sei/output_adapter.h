/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveSEIOutput {
    H2645SEI *sei;
    AVFrame *frame;
    AVCodecContext *avctx;
    AVFrameSideData ***sd;
    int *nb_sd;
    enum AVCodecID codec;
    int seed;
    unsigned bit_depth_luma, bit_depth_chroma;
    const H2645VUI *vui;
    AVAmbientViewingEnvironment *env;
    size_t env_size;
    AVBufferRef *env_ref;
    AVMasteringDisplayMetadata *display;
    AVContentLightMetadata *light;
} FFViveSEIOutput;

static FFViveSEIOutput *csei_output(uint64_t job)
{
    return (FFViveSEIOutput *)(uintptr_t)job;
}

bool ff_vive_csei_out_users(uint64_t job, uint64_t *count)
{
    *count = csei_output(job)->sei->unregistered.nb_buf_ref;
    return true;
}

bool ff_vive_csei_out_has_user(uint64_t job, uint64_t i, uint64_t *present)
{
    *present = !!csei_output(job)->sei->unregistered.buf_ref[i];
    return true;
}

bool ff_vive_csei_out_add_user(uint64_t job, uint64_t i, uint64_t *added)
{
    FFViveSEIOutput *o = csei_output(job);
    *added = !!av_frame_side_data_add(o->sd, o->nb_sd, AV_FRAME_DATA_SEI_UNREGISTERED,
                                      &o->sei->unregistered.buf_ref[i], 0);
    return true;
}

bool ff_vive_csei_out_drop_user(uint64_t job, uint64_t i)
{
    av_buffer_unref(&csei_output(job)->sei->unregistered.buf_ref[i]);
    return true;
}

bool ff_vive_csei_out_reset_users(uint64_t job)
{
    csei_output(job)->sei->unregistered.nb_buf_ref = 0;
    return true;
}

bool ff_vive_csei_out_flags(uint64_t job, uint64_t *ambient, uint64_t *display, uint64_t *light,
                            uint64_t *strict)
{
    FFViveSEIOutput *o = csei_output(job);
    *ambient = o->sei->ambient_viewing_environment.present;
    *display = o->sei->mastering_display.present;
    *light = o->sei->content_light.present;
    *strict = o->avctx->strict_std_compliance >= FF_COMPLIANCE_STRICT;
    return true;
}

bool ff_vive_csei_out_alloc_env(uint64_t job, uint64_t *status)
{
    FFViveSEIOutput *o = csei_output(job);
    o->env = av_ambient_viewing_environment_alloc(&o->env_size);
    *status = o->env ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_csei_out_wrap_env(uint64_t job, uint64_t *status)
{
    FFViveSEIOutput *o = csei_output(job);
    o->env_ref = av_buffer_create((uint8_t *)o->env, o->env_size, NULL, NULL, 0);
    *status = o->env_ref ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_csei_out_free_env(uint64_t job)
{
    av_free(csei_output(job)->env);
    return true;
}

bool ff_vive_csei_out_attach_env(uint64_t job, uint64_t *status)
{
    FFViveSEIOutput *o = csei_output(job);
    *status = (int64_t)ff_frame_new_side_data_from_buf_ext(o->avctx, o->sd, o->nb_sd,
                          AV_FRAME_DATA_AMBIENT_VIEWING_ENVIRONMENT, &o->env_ref);
    return true;
}

bool ff_vive_csei_out_fill_env(uint64_t job, uint64_t luma_den, uint64_t xy_den)
{
    FFViveSEIOutput *o = csei_output(job);
    H2645SEIAmbientViewingEnvironment *s = &o->sei->ambient_viewing_environment;
    o->env->ambient_illuminance = av_make_q(s->ambient_illuminance, luma_den);
    o->env->ambient_light_x = av_make_q(s->ambient_light_x, xy_den);
    o->env->ambient_light_y = av_make_q(s->ambient_light_y, xy_den);
    return true;
}

bool ff_vive_csei_out_new_mastering(uint64_t job, uint64_t *status, uint64_t *writable)
{
    FFViveSEIOutput *o = csei_output(job);
    *status = (int64_t)ff_decode_mastering_display_new_ext(o->avctx, o->sd, o->nb_sd, &o->display);
    *writable = !!o->display;
    return true;
}

bool ff_vive_csei_out_read_primary(uint64_t job, uint64_t i, uint64_t *x, uint64_t *y)
{
    const uint16_t *p = csei_output(job)->sei->mastering_display.display_primaries[i];
    *x = p[0];
    *y = p[1];
    return true;
}

bool ff_vive_csei_out_write_primary(uint64_t job, uint64_t i, uint64_t x, uint64_t y,
                                    uint64_t den)
{
    AVRational *p = csei_output(job)->display->display_primaries[i];
    p[0] = av_make_q(x, den);
    p[1] = av_make_q(y, den);
    return true;
}

bool ff_vive_csei_out_display_bounds(uint64_t job, uint64_t *wx, uint64_t *wy,
                                    uint64_t *low, uint64_t *high)
{
    H2645SEIMasteringDisplay *s = &csei_output(job)->sei->mastering_display;
    *wx = s->white_point[0];
    *wy = s->white_point[1];
    *low = s->min_luminance;
    *high = s->max_luminance;
    return true;
}

bool ff_vive_csei_out_write_bounds(uint64_t job, uint64_t wx, uint64_t wy, uint64_t low,
                                   uint64_t high, uint64_t xy_den, uint64_t luma_den)
{
    AVMasteringDisplayMetadata *d = csei_output(job)->display;
    d->white_point[0] = av_make_q(wx, xy_den);
    d->white_point[1] = av_make_q(wy, xy_den);
    d->min_luminance = av_make_q(low, luma_den);
    d->max_luminance = av_make_q(high, luma_den);
    return true;
}

bool ff_vive_csei_out_display_valid(uint64_t job, uint64_t primaries, uint64_t luminance)
{
    FFViveSEIOutput *o = csei_output(job);
    AVMasteringDisplayMetadata *d = o->display;
    d->has_primaries = primaries;
    d->has_luminance = luminance;
    if (primaries || luminance)
        av_log(o->avctx, AV_LOG_DEBUG, "Mastering Display Metadata:\n");
    if (primaries)
        av_log(o->avctx, AV_LOG_DEBUG,
               "r(%5.4f,%5.4f) g(%5.4f,%5.4f) b(%5.4f %5.4f) wp(%5.4f, %5.4f)\n",
               av_q2d(d->display_primaries[0][0]), av_q2d(d->display_primaries[0][1]),
               av_q2d(d->display_primaries[1][0]), av_q2d(d->display_primaries[1][1]),
               av_q2d(d->display_primaries[2][0]), av_q2d(d->display_primaries[2][1]),
               av_q2d(d->white_point[0]), av_q2d(d->white_point[1]));
    if (luminance)
        av_log(o->avctx, AV_LOG_DEBUG, "min_luminance=%f, max_luminance=%f\n",
               av_q2d(d->min_luminance), av_q2d(d->max_luminance));
    return true;
}

bool ff_vive_csei_out_new_light(uint64_t job, uint64_t *status, uint64_t *writable)
{
    FFViveSEIOutput *o = csei_output(job);
    *status = (int64_t)ff_decode_content_light_new_ext(o->avctx, o->sd, o->nb_sd, &o->light);
    *writable = !!o->light;
    return true;
}

bool ff_vive_csei_out_emit_light(uint64_t job)
{
    FFViveSEIOutput *o = csei_output(job);
    o->light->MaxCLL = o->sei->content_light.max_content_light_level;
    o->light->MaxFALL = o->sei->content_light.max_pic_average_light_level;
    av_log(o->avctx, AV_LOG_DEBUG, "Content Light Level Metadata:\n");
    av_log(o->avctx, AV_LOG_DEBUG, "MaxCLL=%d, MaxFALL=%d\n",
           o->light->MaxCLL, o->light->MaxFALL);
    return true;
}

int ff_h2645_sei_to_context(AVCodecContext *ctx, H2645SEI *sei)
{
    FFViveSEIOutput o = { .sei = sei, .avctx = ctx, .sd = &ctx->decoded_side_data,
                           .nb_sd = &ctx->nb_decoded_side_data };
    uint64_t status;
    return vive_sei_side_data((uintptr_t)&o, &status) ? (int)status : AVERROR_INVALIDDATA;
}
