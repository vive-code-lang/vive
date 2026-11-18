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


bool ff_vive_libvpx_stats_source(uint64_t h, uint64_t *present, uint64_t *bytes)
{
    const char *stats = vpx_setup(h)->av->stats_in;
    *present = stats != NULL; *bytes = stats ? strlen(stats) : 0;
    return true;
}

bool ff_vive_libvpx_stats_allocate(uint64_t h, uint64_t bytes, uint64_t *status)
{
    VpxSetup *j = vpx_setup(h);
    j->v->twopass_stats.sz = bytes;
    int rc = av_reallocp(&j->v->twopass_stats.buf, bytes);
    if (rc < 0) {
        av_log(j->av, AV_LOG_ERROR, "Stat buffer alloc (%zu bytes) failed\n", (size_t)bytes);
        j->v->twopass_stats.sz = 0;
    }
    *status = (int64_t)rc;
    return true;
}

bool ff_vive_libvpx_stats_decode(uint64_t h, uint64_t *bytes)
{
    VpxSetup *j = vpx_setup(h);
    *bytes = (int64_t)av_base64_decode(j->v->twopass_stats.buf, j->av->stats_in, j->v->twopass_stats.sz);
    return true;
}

bool ff_vive_libvpx_stats_bind(uint64_t h, uint64_t bytes)
{
    VpxSetup *j = vpx_setup(h);
    j->v->twopass_stats.sz = bytes;
    j->cfg.rc_twopass_stats_in = j->v->twopass_stats;
    return true;
}

bool ff_vive_libvpx_next_option(uint64_t h, uint64_t *available)
{
    VpxSetup *j = vpx_setup(h);
    j->option = av_dict_iterate(j->v->vpx_ts_parameters, j->option);
    *available = j->option != NULL;
    return true;
}

bool ff_vive_libvpx_parse_option(uint64_t h)
{
    VpxSetup *j = vpx_setup(h);
    if (vpx_ts_param_parse(j->v, &j->cfg, j->option->key, j->option->value, j->av->codec_id) < 0)
        av_log(j->av, AV_LOG_WARNING, "Error parsing option '%s = %s'.\n", j->option->key, j->option->value);
    return true;
}

bool ff_vive_libvpx_open(uint64_t h, uint64_t alpha, uint64_t *status, uint64_t *layers)
{
    VpxSetup *j = vpx_setup(h);
    vpx_codec_enc_cfg_t cfg = j->cfg;
    vpx_codec_ctx_t *encoder = alpha ? &j->v->encoder_alpha : &j->v->encoder;
    if (alpha) cfg.g_profile = (j->flags & VPX_CODEC_USE_HIGHBITDEPTH) ? 2 : 0;
    int rc = vpx_codec_enc_init(encoder, j->iface, &cfg, j->flags);
    if (rc != VPX_CODEC_OK) {
        if (!alpha) dump_enc_cfg(j->av, &j->cfg, AV_LOG_WARNING);
        log_encoder_error(j->av, encoder, alpha ? "Failed to initialize alpha encoder" : "Failed to initialize encoder");
    } else if (!alpha) {
        dump_enc_cfg(j->av, &j->cfg, AV_LOG_DEBUG);
    }
    *status = rc == VPX_CODEC_OK ? 0 : (int64_t)AVERROR(EINVAL);
    *layers = j->cfg.ts_number_layers;
    return true;
}

bool ff_vive_libvpx_svc_layer(uint64_t h, uint64_t index)
{
#if CONFIG_LIBVPX_VP9_ENCODER
    VpxSetup *j = vpx_setup(h);
    j->svc.min_quantizers[index] = j->cfg.rc_min_quantizer;
    j->svc.max_quantizers[index] = j->cfg.rc_max_quantizer;
#endif
    return true;
}

bool ff_vive_libvpx_svc(uint64_t h)
{
#if CONFIG_LIBVPX_VP9_ENCODER && VPX_ENCODER_ABI_VERSION >= 12
    VpxSetup *j = vpx_setup(h);
    j->svc.scaling_factor_num[0] = j->svc.scaling_factor_den[0] = j->cfg.g_h;
    codecctl_int(j->av, VP9E_SET_SVC, 1);
    codecctl_intp(j->av, VP9E_SET_SVC_PARAMETERS, (int *)&j->svc);
#endif
    return true;
}

bool ff_vive_libvpx_current_mode(uint64_t h, uint64_t *mode) { *mode = vpx_setup(h)->cfg.rc_end_usage; return true; }

bool ff_vive_libvpx_publish_config(uint64_t h, uint64_t rate, uint64_t *rc)
{
    VpxSetup *j = vpx_setup(h);
    AVCodecContext *av = j->av;
    av_log(av, AV_LOG_DEBUG, "Using deadline: %d\n", j->v->deadline);
    vpx_img_wrap(&j->v->rawimg, j->image, av->width, av->height, 1, (unsigned char *)1);
#if CONFIG_LIBVPX_VP9_ENCODER
    if (IS_VP9(av) && (j->caps & VPX_CODEC_CAP_HIGHBITDEPTH)) j->v->rawimg.bit_depth = j->cfg.g_bit_depth;
#endif
    AVCPBProperties *props = ff_encode_add_cpb_side_data(av);
    *rc = props ? 0 : (int64_t)AVERROR(ENOMEM);
    if (props) {
        if (rate) {
            props->max_bitrate = av->rc_max_rate;
            props->min_bitrate = av->rc_min_rate;
            props->avg_bitrate = av->bit_rate;
        }
        props->buffer_size = av->rc_buffer_size;
    }
    return true;
}

bool ff_vive_vpx_setup_message(uint64_t h, uint64_t message, uint64_t *rc)
{
    VpxSetup *j = vpx_setup(h);
    AVCodecContext *av = j->av;
    *rc = (int64_t)AVERROR(EINVAL);
    switch (message) {
    case 0: av_log(av, AV_LOG_ERROR, "Pixel format '%s' is not widely supported. Use -strict experimental to use it anyway, or use 'yuva420p' pixel format instead.\n", av_get_pix_fmt_name(av->pix_fmt)); break;
    case 1: av_log(av, AV_LOG_ERROR, "Rate control parameters set without a bitrate\n"); break;
    case 2: av_log(av, AV_LOG_WARNING, "Bitrate not specified for constrained quality mode, using default of %dkbit/sec\n", j->cfg.rc_target_bitrate); *rc = 0; break;
    case 3: av_log(av, AV_LOG_WARNING, "Neither bitrate nor constrained quality specified, using default CRF of %d and bitrate of %dkbit/sec\n", j->v->crf, j->cfg.rc_target_bitrate); *rc = 0; break;
    case 4: av_log(av, AV_LOG_WARNING, "Neither bitrate nor constrained quality specified, using default CRF of %d\n", j->v->crf); *rc = 0; break;
    case 5: av_log(av, AV_LOG_ERROR, "CQ level %d must be between minimum and maximum quantizer value (%d-%d)\n", j->v->crf, j->cfg.rc_min_quantizer, j->cfg.rc_max_quantizer); break;
    case 6: av_log(av, AV_LOG_ERROR, "No stats file for second pass\n"); *rc = (int64_t)AVERROR_INVALIDDATA; break;
    case 8: av_log(av, AV_LOG_ERROR, "Stat buffer decode failed\n"); *rc = (int64_t)AVERROR_INVALIDDATA; break;
    case 9: av_log(av, AV_LOG_ERROR, "Transparency encoding with auto_alt_ref does not work\n"); break;
    case 10: av_log(av, AV_LOG_ERROR, "Transparency encoding with screen mode with aggressive rate control not supported\n"); break;
    case 12: av_log(av, AV_LOG_WARNING, "Unsupported colorspace (%d)\n", av->colorspace); *rc = 0; break;
    case 13: av_log(av, AV_LOG_WARNING, "Unsupported color range (%d)\n", av->color_range); *rc = 0; break;
    }
    return true;
}

typedef struct VpxOption { size_t field; int control; } VpxOption;
#define OPTION(f, id) { offsetof(VPxContext, f), id }
#define CONTROL(id) { 0, id }
static const VpxOption vpx_options[] = {
    OPTION(cpu_used, VP8E_SET_CPUUSED), OPTION(auto_alt_ref, VP8E_SET_ENABLEAUTOALTREF),
    OPTION(arnr_max_frames, VP8E_SET_ARNR_MAXFRAMES), OPTION(arnr_strength, VP8E_SET_ARNR_STRENGTH),
    OPTION(arnr_type, VP8E_SET_ARNR_TYPE), OPTION(tune, VP8E_SET_TUNING), OPTION(sharpness, VP8E_SET_SHARPNESS),
    OPTION(noise_sensitivity, VP8E_SET_NOISE_SENSITIVITY), CONTROL(VP8E_SET_TOKEN_PARTITIONS),
    OPTION(static_thresh, VP8E_SET_STATIC_THRESHOLD), OPTION(crf, VP8E_SET_CQ_LEVEL),
    OPTION(max_intra_rate, VP8E_SET_MAX_INTRA_BITRATE_PCT),
#if CONFIG_LIBVPX_VP9_ENCODER
    OPTION(lossless, VP9E_SET_LOSSLESS), OPTION(tile_columns, VP9E_SET_TILE_COLUMNS),
    OPTION(tile_rows, VP9E_SET_TILE_ROWS), OPTION(frame_parallel, VP9E_SET_FRAME_PARALLEL_DECODING),
    OPTION(aq_mode, VP9E_SET_AQ_MODE),
#if VPX_ENCODER_ABI_VERSION >= 12
    CONTROL(VP9E_SET_TARGET_LEVEL),
#else
    CONTROL(-1),
#endif
#ifdef VPX_CTRL_VP9E_SET_ROW_MT
    OPTION(row_mt, VP9E_SET_ROW_MT),
#else
    CONTROL(-1),
#endif
#ifdef VPX_CTRL_VP9E_SET_TUNE_CONTENT
    OPTION(tune_content, VP9E_SET_TUNE_CONTENT),
#else
    CONTROL(-1),
#endif
#ifdef VPX_CTRL_VP9E_SET_TPL
    OPTION(tpl_model, VP9E_SET_TPL),
#else
    CONTROL(-1),
#endif
#ifdef VPX_CTRL_VP9E_SET_MIN_GF_INTERVAL
    OPTION(min_gf_interval, VP9E_SET_MIN_GF_INTERVAL),
#else
    CONTROL(-1),
#endif
#endif
    [22] = OPTION(screen_content_mode, VP8E_SET_SCREEN_CONTENT_MODE),
#if CONFIG_LIBVPX_VP9_ENCODER
    [23] = CONTROL(VP9E_SET_COLOR_SPACE),
#if VPX_ENCODER_ABI_VERSION >= 11
    [24] = CONTROL(VP9E_SET_COLOR_RANGE),
#else
    [24] = CONTROL(-1),
#endif
#endif
};
#undef CONTROL
#undef OPTION

bool ff_vive_libvpx_setting(uint64_t h, uint64_t n, uint64_t *out)
{
    VpxSetup *j = vpx_setup(h);
    const VpxOption *opt = &vpx_options[n];
    if (n == 0) av_log(j->av, AV_LOG_DEBUG, "vpx_codec_control\n");
    if (opt->control < 0) *out = (uint64_t)-1;
    else if (n == 8) *out = av_log2(j->av->slices);
    else if (n == 17) *out = j->v->level < 0 ? 255 : (int64_t)lrint(j->v->level * 10);
    else *out = (int64_t)*(const int *)((const uint8_t *)j->v + opt->field);
    return true;
}

bool ff_vive_libvpx_issue(uint64_t h, uint64_t n, uint64_t value)
{
    int id = vpx_options[n].control;
    if (id >= 0) codecctl_int(vpx_setup(h)->av, id, (int)value);
    return true;
}

bool ff_vive_libvpx_altref(uint64_t h, uint64_t value) { vpx_setup(h)->v->auto_alt_ref = value; return true; }

bool ff_vive_libvpx_colors(uint64_t h, uint64_t *current, uint64_t *native, uint64_t *range)
{
    VpxSetup *j = vpx_setup(h);
    *current = j->v->vpx_cs; *native = 255;
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(libvpx_colors); ++i)
        if (libvpx_colors[i] == j->av->colorspace) { *native = i; break; }
#if VPX_ENCODER_ABI_VERSION >= 11
    switch (j->av->color_range) {
    case AVCOL_RANGE_UNSPECIFIED: case AVCOL_RANGE_MPEG: *range = VPX_CR_STUDIO_RANGE; break;
    case AVCOL_RANGE_JPEG: *range = VPX_CR_FULL_RANGE; break;
    default: *range = 255; break;
    }
#else
    *range = 0;
#endif
    return true;
}

static av_cold int vpx_init(AVCodecContext *av, const vpx_codec_iface_t *iface)
{
    VpxSetup j = { .av = av, .v = av->priv_data, .iface = iface, .image = VPX_IMG_FMT_I420,
                   .flags = (av->flags & AV_CODEC_FLAG_PSNR) ? VPX_CODEC_USE_PSNR : 0 };
#if CONFIG_LIBVPX_VP9_ENCODER
    j.caps = vpx_codec_get_caps(iface);
#endif
    uint64_t result;
    av_assert0(vive_libvpx_encoder_open((uintptr_t)&j, &result));
    return (int)result;
}
