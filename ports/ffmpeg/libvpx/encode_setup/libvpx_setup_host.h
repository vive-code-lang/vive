/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Copyright (c) 2010, Google, Inc. */
#include "vive_libvpx_setup.h"
#include "image_formats.h"

typedef struct VpxSetup {
    AVCodecContext *av;
    VPxContext *v;
    const vpx_codec_iface_t *iface;
    vpx_codec_enc_cfg_t cfg;
    vpx_codec_flags_t flags;
    vpx_img_fmt_t image;
    const AVDictionaryEntry *option;
#if CONFIG_LIBVPX_VP9_ENCODER
    vpx_codec_caps_t caps;
    vpx_svc_extra_cfg_t svc;
#endif
} VpxSetup;

static VpxSetup *vpx_setup(uint64_t h) { return (VpxSetup *)(uintptr_t)h; }

bool ff_vive_libvpx_initial(uint64_t h, uint64_t *vp9, uint64_t *alpha, uint64_t *ordinary, uint64_t *strict,
                            uint64_t *requested, uint64_t *limit, uint64_t *pass1, uint64_t *pass2, uint64_t *legacy)
{
    VpxSetup *j = vpx_setup(h);
    AVCodecContext *av = j->av;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(av->pix_fmt);
    *vp9 = IS_VP9(av);
    *alpha = desc && (desc->flags & AV_PIX_FMT_FLAG_ALPHA);
    *ordinary = av->pix_fmt == AV_PIX_FMT_YUVA420P;
    *strict = av->strict_std_compliance > FF_COMPLIANCE_EXPERIMENTAL;
    *requested = av->thread_count; *limit = MAX_VPX_THREADS;
    *pass1 = !!(av->flags & AV_CODEC_FLAG_PASS1); *pass2 = !!(av->flags & AV_CODEC_FLAG_PASS2);
    *legacy = !!(j->v->flags & VP8F_AUTO_ALT_REF);
    av_log(av, AV_LOG_INFO, "%s\n", vpx_codec_version_str());
    av_log(av, AV_LOG_VERBOSE, "%s\n", vpx_codec_build_config());
    return true;
}

bool ff_vive_libvpx_mark_alpha(uint64_t h) { vpx_setup(h)->v->is_alpha = 1; return true; }
bool ff_vive_libvpx_encoder_cpus(uint64_t *out) { *out = av_cpu_count(); return true; }

bool ff_vive_libvpx_defaults(uint64_t h, uint64_t *out)
{
    VpxSetup *j = vpx_setup(h);
    int rc = vpx_codec_enc_config_default(j->iface, &j->cfg, 0);
    if (rc != VPX_CODEC_OK) av_log(j->av, AV_LOG_ERROR, "Failed to get config: %s\n", vpx_codec_err_to_string(rc));
    *out = rc == VPX_CODEC_OK ? 0 : (int64_t)AVERROR(EINVAL);
    return true;
}

bool ff_vive_libvpx_fifo(uint64_t h, uint64_t *rc)
{
    VPxContext *v = vpx_setup(h)->v;
    v->fifo = av_fifo_alloc2(1, sizeof(FrameData), AV_FIFO_FLAG_AUTO_GROW);
    *rc = v->fifo ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_libvpx_choose_format(uint64_t h, uint64_t *rc)
{
    *rc = 0;
#if CONFIG_LIBVPX_VP9_ENCODER
    VpxSetup *j = vpx_setup(h);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(j->av->pix_fmt);
    uint64_t profile, layout, rgb, wide, valid;
    j->cfg.g_bit_depth = j->cfg.g_input_bit_depth = desc->comp[0].depth;
    av_assert0(vive_libvpx_encode_image((const uint8_t *)libvpx_pixels, sizeof(libvpx_pixels), j->av->pix_fmt,
                                        !!(j->caps & VPX_CODEC_CAP_HIGHBITDEPTH), HAVE_BIGENDIAN,
                                        &profile, &layout, &rgb, &wide, &valid));
    if (rgb) j->v->vpx_cs = VPX_CS_SRGB;
    if (valid) {
        j->cfg.g_profile = profile;
        j->image = libvpx_layouts[layout] | (wide ? VPX_IMG_FMT_HIGHBITDEPTH : 0);
        if (wide) j->flags |= VPX_CODEC_USE_HIGHBITDEPTH;
    } else {
        av_log(j->av, AV_LOG_ERROR, "Unsupported pixel format.\n");
        *rc = (int64_t)AVERROR(EINVAL);
    }
#endif
    return true;
}

bool ff_vive_vpx_rate_request(uint64_t h, uint64_t *bitrate, uint64_t *minrate, uint64_t *maxrate, uint64_t *buffer,
                              uint64_t *occupancy, uint64_t *crf, uint64_t *lossless, uint64_t *qmin, uint64_t *qmax,
                              uint64_t *mode, uint64_t *target, uint64_t *minq, uint64_t *maxq, uint64_t *buf,
                              uint64_t *initial, uint64_t *minsection, uint64_t *maxsection)
{
    VpxSetup *j = vpx_setup(h);
    AVCodecContext *av = j->av;
    *bitrate = av->bit_rate; *minrate = av->rc_min_rate; *maxrate = av->rc_max_rate;
    *buffer = av->rc_buffer_size; *occupancy = av->rc_initial_buffer_occupancy;
    *crf = (int64_t)j->v->crf; *lossless = (int64_t)j->v->lossless;
    *qmin = (int64_t)av->qmin; *qmax = (int64_t)av->qmax;
    *mode = j->cfg.rc_end_usage; *target = j->cfg.rc_target_bitrate;
    *minq = j->cfg.rc_min_quantizer; *maxq = j->cfg.rc_max_quantizer;
    *buf = j->cfg.rc_buf_sz; *initial = j->cfg.rc_buf_initial_sz;
    *minsection = j->cfg.rc_2pass_vbr_minsection_pct; *maxsection = j->cfg.rc_2pass_vbr_maxsection_pct;
    return true;
}

bool ff_vive_vpx_rate_set(uint64_t h, uint64_t bitrate, uint64_t crf, uint64_t mode, uint64_t target,
                          uint64_t set_target, uint64_t minq, uint64_t maxq)
{
    VpxSetup *j = vpx_setup(h);
    dump_enc_cfg(j->av, &j->cfg, AV_LOG_DEBUG);
    j->av->bit_rate = bitrate; j->v->crf = (int)crf;
    j->cfg.rc_end_usage = mode; j->cfg.rc_target_bitrate = target;
#if CONFIG_LIBVPX_VP9_ENCODER
    if (set_target) j->cfg.ss_target_bitrate[0] = target;
#endif
    j->cfg.rc_min_quantizer = minq; j->cfg.rc_max_quantizer = maxq;
    return true;
}

bool ff_vive_vpx_buffer_set(uint64_t h, uint64_t minsection, uint64_t maxsection, uint64_t buffer,
                            uint64_t initial, uint64_t optimal)
{
    vpx_codec_enc_cfg_t *cfg = &vpx_setup(h)->cfg;
    cfg->rc_2pass_vbr_minsection_pct = minsection; cfg->rc_2pass_vbr_maxsection_pct = maxsection;
    cfg->rc_buf_sz = buffer; cfg->rc_buf_initial_sz = initial; cfg->rc_buf_optimal_sz = optimal;
    return true;
}

bool ff_vive_libvpx_options(uint64_t h, uint64_t *gop, uint64_t *minimum, uint64_t *under, uint64_t *over, uint64_t *corpus)
{
    VpxSetup *j = vpx_setup(h);
    *gop = (int64_t)j->av->gop_size; *minimum = (int64_t)j->av->keyint_min;
    *under = (int64_t)j->v->rc_undershoot_pct; *over = (int64_t)j->v->rc_overshoot_pct;
    *corpus = (int64_t)j->v->corpus_complexity;
    return true;
}

bool ff_vive_libvpx_picture_options(uint64_t h, uint64_t threads, uint64_t pass, uint64_t lag,
                                    uint64_t minimum, uint64_t maximum, uint64_t under, uint64_t over, uint64_t corpus)
{
    VpxSetup *j = vpx_setup(h);
    vpx_codec_enc_cfg_t *cfg = &j->cfg;
    AVCodecContext *av = j->av;
    VPxContext *v = j->v;
    cfg->g_w = av->width; cfg->g_h = av->height;
    cfg->g_timebase.num = av->time_base.num; cfg->g_timebase.den = av->time_base.den;
    cfg->g_threads = threads; cfg->g_pass = pass; cfg->g_lag_in_frames = lag ? v->lag_in_frames : 0;
    cfg->rc_dropframe_thresh = v->drop_threshold; cfg->rc_2pass_vbr_bias_pct = lrint(av->qcompress * 100);
    if (minimum) cfg->kf_min_dist = av->keyint_min;
    if (maximum) cfg->kf_max_dist = av->gop_size;
    if (under) cfg->rc_undershoot_pct = v->rc_undershoot_pct;
    if (over) cfg->rc_overshoot_pct = v->rc_overshoot_pct;
#if CONFIG_LIBVPX_VP9_ENCODER && VPX_ENCODER_ABI_VERSION >= 14
    if (corpus) cfg->rc_2pass_vbr_corpus_complexity = v->corpus_complexity;
#endif
    if (av->profile != AV_PROFILE_UNKNOWN) cfg->g_profile = av->profile;
    cfg->g_error_resilient = v->error_resilient || (v->flags & VP8F_ERROR_RESILIENT);
    return true;
}
