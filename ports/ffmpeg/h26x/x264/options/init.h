/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "x264_options_api.h"

static av_always_inline uint32_t xco_float_bits(float value)
{
    uint32_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}

static av_always_inline float xco_float(uint64_t value)
{
    uint32_t bits = value;
    float number;
    memcpy(&number, &bits, sizeof(number));
    return number;
}

#define XCO_CONTEXT \
    av_unused AVCodecContext *avctx = xco_codec(job); \
    av_unused X264Context *x4 = avctx->priv_data
#define XCO_FIELD(name, value, destination, read, write) \
bool ff_vive_xo_get_##name(uint64_t job, uint64_t *result) \
{ XCO_CONTEXT; *result = read(value); return true; } \
bool ff_vive_xo_put_##name(uint64_t job, uint64_t new_value) \
{ XCO_CONTEXT; destination = write(new_value); return true; }
#define XCO_INTEGER(name, value, destination) XCO_FIELD(name, value, destination, (int64_t), (int32_t))
#define XCO_FLOAT(name, value, destination) XCO_FIELD(name, value, destination, xco_float_bits, xco_float)
#include "fields.inc"
#undef XCO_INTEGER
#undef XCO_FLOAT
#undef XCO_FIELD

/* x264 option services. */

bool ff_vive_xo_initial(uint64_t job, uint64_t *quality, uint64_t *mpeg, uint64_t *preset, uint64_t *tune, uint64_t *flags)
{
    XCO_CONTEXT;
    *quality = avctx->global_quality;
    *mpeg = CONFIG_LIBX262_ENCODER && avctx->codec_id == AV_CODEC_ID_MPEG2VIDEO;
    *preset = x4->preset != NULL; *tune = x4->tune != NULL;
    *flags = (uint32_t)avctx->flags;
    return true;
}

bool ff_vive_xo_qscale_warning(uint64_t job)
{
    XCO_CONTEXT;
    av_log(avctx, AV_LOG_WARNING, "-qscale is ignored, -crf is recommended.\n");
    return true;
}

bool ff_vive_xo_mpeg_defaults(uint64_t job)
{
#if CONFIG_LIBX262_ENCODER
    XCO_CONTEXT;
    x4->params.b_mpeg2 = 1;
    x264_param_default_mpeg2(&x4->params);
#endif
    return true;
}

bool ff_vive_xo_defaults(uint64_t job)
{
    XCO_CONTEXT;
    x264_param_default(&x4->params);
    return true;
}

bool ff_vive_xo_deblocking(uint64_t job, uint64_t flag)
{
    XCO_CONTEXT;
    x4->params.b_deblocking_filter = flag;
    return true;
}

bool ff_vive_xo_apply_preset(uint64_t job, uint64_t *rc)
{
    XCO_CONTEXT;
    *rc = (uint32_t)x264_param_default_preset(&x4->params, x4->preset, x4->tune);
    return true;
}

bool ff_vive_xo_diagnostic(uint64_t job, uint64_t kind)
{
    XCO_CONTEXT;
    switch (kind) {
    case 0: av_log(avctx, AV_LOG_ERROR, "Error setting preset/tune %s/%s.\n", x4->preset, x4->tune); break;
    case 1: av_log(avctx, AV_LOG_ERROR, "bit_rate and rc_max_rate > %d000 not supported by libx264\n", INT_MAX); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "x264 too old for AVC Intra 300/480, at least version 164 needed\n"); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "Error setting profile %s.\n", x4->profile); break;
    }
    return true;
}

bool ff_vive_xo_catalog_header(uint64_t job, uint64_t which)
{
    XCO_CONTEXT;
    static const char *const titles[] = { "Possible presets:", "Possible tunes:", "Possible profiles:" };
    av_log(avctx, AV_LOG_INFO, "%s", titles[which]);
    return true;
}

bool ff_vive_xo_catalog_entry(uint64_t job, uint64_t which, uint64_t i, uint64_t *entry)
{
    const char *const *tables[] = { x264_preset_names, x264_tune_names, x264_profile_names };
    *entry = (uintptr_t)tables[which][i];
    return true;
}

bool ff_vive_xo_log_name(uint64_t job, uint64_t entry)
{
    XCO_CONTEXT;
    av_log(avctx, AV_LOG_INFO, " %s", (const char *)(uintptr_t)entry);
    return true;
}

bool ff_vive_xo_catalog_end(uint64_t job)
{
    XCO_CONTEXT;
    av_log(avctx, AV_LOG_INFO, "\n");
    return true;
}

bool ff_vive_xo_install_format(uint64_t job, uint64_t *full)
{
    XCO_CONTEXT;
    X264PixelBinding pix = xco_format(avctx->pix_fmt);
    x4->params.pf_log = X264_log; x4->params.p_log_private = avctx;
    x4->params.i_log_level = X264_LOG_DEBUG; x4->params.i_csp = pix.csp;
    x4->params.i_bitdepth = av_pix_fmt_desc_get(avctx->pix_fmt)->comp[0].depth;
    *full = pix.legacy_full;
    return true;
}

static const char *const xco_direct_keys[] = { "weightp", "level", "psy-rd", "deblock", "partitions", "stats" };
static const char *xco_direct_value(const X264Context *x4, uint64_t i)
{
    const char *const values[] = { x4->wpredp, x4->level, x4->psy_rd, x4->deblock, x4->partitions, x4->stats };
    return values[i];
}

bool ff_vive_xo_direct_present(uint64_t job, uint64_t i, uint64_t *present)
{
    XCO_CONTEXT;
    *present = xco_direct_value(x4, i) != NULL;
    return true;
}

bool ff_vive_xo_apply_direct(uint64_t job, uint64_t i, uint64_t *rc)
{
    XCO_CONTEXT;
    *rc = (uint32_t)x264_param_parse(&x4->params, xco_direct_keys[i], xco_direct_value(x4, i));
    return true;
}

bool ff_vive_xo_direct_error(uint64_t job, uint64_t i)
{
    XCO_CONTEXT;
    av_log(avctx, AV_LOG_ERROR, "Error parsing option '%s' with value '%s'.\n", xco_direct_keys[i], xco_direct_value(x4, i));
    return true;
}

bool ff_vive_xo_rates(uint64_t job, uint64_t *rate, uint64_t *ceiling, uint64_t *size, uint64_t *fullness)
{
    XCO_CONTEXT;
    *rate = avctx->bit_rate;
    *ceiling = avctx->rc_max_rate;
    *size = avctx->rc_buffer_size;
    *fullness = avctx->rc_initial_buffer_occupancy;
    return true;
}

bool ff_vive_xo_rate_mode(uint64_t job, uint64_t id)
{
    XCO_CONTEXT;
    static const int modes[] = { X264_RC_CQP, X264_RC_CRF, X264_RC_ABR };
    x4->params.rc.i_rc_method = modes[id];
    return true;
}

bool ff_vive_xo_bitrate(uint64_t job, uint64_t rate)
{
    XCO_CONTEXT;
    x4->params.rc.i_bitrate = (int32_t)rate;
    return true;
}

bool ff_vive_xo_vbv(uint64_t job, uint64_t size, uint64_t ceiling, uint64_t stat_write)
{
    XCO_CONTEXT;
    x4->params.rc.i_vbv_buffer_size = (int32_t)size; x4->params.rc.i_vbv_max_bitrate = (int32_t)ceiling;
    x4->params.rc.b_stat_write = stat_write;
    return true;
}

bool ff_vive_xo_pass_two(uint64_t job)
{
    XCO_CONTEXT;
    x4->params.rc.b_stat_read = 1;
    return true;
}

bool ff_vive_xo_initial_fill(uint64_t job, uint64_t bits)
{
    XCO_CONTEXT;
    x4->params.rc.f_vbv_buffer_init = xco_float(bits);
    return true;
}

bool ff_vive_xo_level_state(uint64_t job, uint64_t *level, uint64_t *w, uint64_t *h, uint64_t *bound)
{
    XCO_CONTEXT;
    *level = x4->params.i_level_idc;
    *w = avctx->width;
    *h = avctx->height;
    *bound = x4->params.i_frame_reference;
    return true;
}

bool ff_vive_xo_level_entry(uint64_t job, uint64_t i, uint64_t *id, uint64_t *dpb)
{
    *id = x264_levels[i].level_idc; *dpb = x264_levels[i].dpb;
    return true;
}

bool ff_vive_xo_constant_rate(uint64_t job)
{
    XCO_CONTEXT;
    x4->params.b_vfr_input = 0;
    return true;
}

bool ff_vive_xo_sony(uint64_t job)
{
#if X264_BUILD >= 164
    XCO_CONTEXT;
    x4->params.i_avcintra_flavor = X264_AVCINTRA_FLAVOR_SONY;
#endif
    return true;
}

bool ff_vive_xo_mode_flags(uint64_t job, uint64_t *fast, uint64_t *explicit_profile, uint64_t *id)
{
    XCO_CONTEXT;
    *fast = x4->fastfirstpass;
    *explicit_profile = (x4->profile_opt!=NULL);
    *id = avctx->profile;
    return true;
}

bool ff_vive_xo_fast_pass(uint64_t job)
{
    XCO_CONTEXT;
    x264_param_apply_fastfirstpass(&x4->params);
    return true;
}

bool ff_vive_xo_profile_name(uint64_t job, uint64_t id, uint64_t *present)
{
    XCO_CONTEXT;
    const char *const names[] = { x4->profile_opt, "baseline", "high", "high10", "high422", "high444", "main" };
    x4->profile = names[id]; *present = x4->profile != NULL;
    return true;
}

bool ff_vive_xo_apply_profile(uint64_t job, uint64_t *rc)
{
    XCO_CONTEXT;
    *rc = (uint32_t)x264_param_apply_profile(&x4->params, x4->profile);
    return true;
}

bool ff_vive_xo_video(uint64_t job, uint64_t *fnumer, uint64_t *fden, uint64_t *tn, uint64_t *td, uint64_t *threads, uint64_t *range, uint64_t *matrix, uint64_t *primary, uint64_t *transfer, uint64_t *loc)
{
    XCO_CONTEXT;
    *fnumer = avctx->framerate.num;
    *fden = avctx->framerate.den;
    *tn = avctx->time_base.num;
    *td = avctx->time_base.den;
    *threads = avctx->thread_type;
    *range = avctx->color_range;
    *matrix = avctx->colorspace;
    *primary = avctx->color_primaries;
    *transfer = avctx->color_trc;
    *loc = avctx->chroma_sample_location;
    return true;
}

bool ff_vive_xo_set_video(uint64_t job, uint64_t fnumer, uint64_t fden, uint64_t psnr, uint64_t interlaced, uint64_t open_gop)
{
    XCO_CONTEXT;
    int sw, sh;
    x4->params.i_width = avctx->width; x4->params.i_height = avctx->height;
    av_reduce(&sw, &sh, avctx->sample_aspect_ratio.num, avctx->sample_aspect_ratio.den, 4096);
    x4->params.vui.i_sar_width = sw; x4->params.vui.i_sar_height = sh;
    x4->params.i_timebase_num = avctx->time_base.num; x4->params.i_timebase_den = avctx->time_base.den;
    x4->params.i_fps_num = fnumer; x4->params.i_fps_den = fden;
    x4->params.analyse.b_psnr = psnr; x4->params.i_threads = avctx->thread_count;
    x4->params.b_interlaced = interlaced; x4->params.b_open_gop = open_gop; x4->params.i_slice_count = avctx->slices;
    return true;
}

bool ff_vive_xo_slice_threads(uint64_t job, uint64_t value)
{
    XCO_CONTEXT;
    x4->params.b_sliced_threads = value;
    return true;
}

bool ff_vive_xo_fullrange(uint64_t job, uint64_t value)
{
    XCO_CONTEXT;
    x4->params.vui.b_fullrange = value;
    return true;
}

bool ff_vive_xo_matrix(uint64_t job, uint64_t value)
{
    XCO_CONTEXT;
    x4->params.vui.i_colmatrix = value;
    return true;
}

bool ff_vive_xo_primary(uint64_t job, uint64_t value)
{
    XCO_CONTEXT;
    x4->params.vui.i_colorprim = value;
    return true;
}

bool ff_vive_xo_transfer(uint64_t job, uint64_t value)
{
    XCO_CONTEXT;
    x4->params.vui.i_transfer = value;
    return true;
}

bool ff_vive_xo_location(uint64_t job, uint64_t value)
{
    XCO_CONTEXT;
    x4->params.vui.i_chroma_loc = value;
    return true;
}

bool ff_vive_xo_headers(uint64_t job, uint64_t value)
{
    XCO_CONTEXT;
    x4->params.b_repeat_headers = value;
    return true;
}

bool ff_vive_xo_hdr(uint64_t job)
{
    XCO_CONTEXT;
    handle_side_data(avctx, &x4->params);
    return true;
}

bool ff_vive_xo_recon(uint64_t job)
{
    XCO_CONTEXT;
    x4->params.b_full_recon = 1;
    return true;
}

bool ff_vive_xo_custom_text(uint64_t job, uint64_t *present)
{
    XCO_CONTEXT;
    *present = (x4->x264opts!=NULL);
    return true;
}

bool ff_vive_xo_string(uint64_t job, uint64_t *rc)
{
    XCO_CONTEXT;
    return vive_x264_option_string((const uint8_t *)x4->x264opts, strlen(x4->x264opts), job, rc);
}

bool ff_vive_xo_dict_next(uint64_t job, uint64_t cursor, uint64_t *next)
{
    XCO_CONTEXT;
    *next = (uintptr_t)av_dict_iterate(x4->x264_params, (const AVDictionaryEntry *)(uintptr_t)cursor);
    return true;
}

bool ff_vive_xo_dict_apply(uint64_t job, uint64_t entry, uint64_t *rc)
{
    XCO_CONTEXT;
    const AVDictionaryEntry *en = (const AVDictionaryEntry *)(uintptr_t)entry;
    *rc = (uint32_t)x264_param_parse(&x4->params, en->key, en->value);
    return true;
}

bool ff_vive_xo_dict_warning(uint64_t job, uint64_t entry)
{
    XCO_CONTEXT;
    const AVDictionaryEntry *en = (const AVDictionaryEntry *)(uintptr_t)entry;
    av_log(avctx, AV_LOG_WARNING, "Error parsing option '%s = %s'.\n", en->key, en->value);
    return true;
}

bool ff_vive_xo_mb_info(uint64_t job)
{
    XCO_CONTEXT;
    x4->params.analyse.b_mb_info = x4->mb_info;
    return true;
}

bool ff_vive_xo_final_state(uint64_t job, uint64_t *frames, uint64_t *pyramid, uint64_t *max_b, uint64_t *rate)
{
    XCO_CONTEXT;
    *frames = x4->params.i_bframe;
    *pyramid = x4->params.i_bframe_pyramid;
    *max_b = avctx->max_b_frames;
    *rate = x4->params.rc.i_bitrate;
    return true;
}

bool ff_vive_xo_report(uint64_t job, uint64_t levels, uint64_t rate)
{
    XCO_CONTEXT;
    avctx->has_b_frames = levels; avctx->bit_rate = (int64_t)rate;
    return true;
}

bool ff_vive_xo_max_b_zero(uint64_t job)
{
    XCO_CONTEXT;
    avctx->max_b_frames = 0;
    return true;
}

bool ff_vive_xo_open(uint64_t job, uint64_t *opened)
{
    XCO_CONTEXT;
    x4->enc = x264_encoder_open(&x4->params);
    *opened = x4->enc != NULL;
    return true;
}

bool ff_vive_xo_extradata(uint64_t job, uint64_t *rc)
{
    XCO_CONTEXT;
    *rc = (uint32_t)set_extradata(avctx);
    return true;
}

bool ff_vive_xo_cpb(uint64_t job, uint64_t *object, uint64_t *buffer, uint64_t *maximum, uint64_t *average)
{
    XCO_CONTEXT;
    *object = (uintptr_t)ff_encode_add_cpb_side_data(avctx);
    *buffer = x4->params.rc.i_vbv_buffer_size; *maximum = x4->params.rc.i_vbv_max_bitrate;
    *average = x4->params.rc.i_bitrate;
    return true;
}

bool ff_vive_xo_set_cpb(uint64_t object, uint64_t size, uint64_t maximum, uint64_t average)
{
    AVCPBProperties *cpb = (AVCPBProperties *)(uintptr_t)object;
    cpb->buffer_size = size; cpb->max_bitrate = maximum; cpb->avg_bitrate = average;
    return true;
}

bool ff_vive_xo_delay(uint64_t job, uint64_t *count)
{
    XCO_CONTEXT;
    *count = x264_encoder_maximum_delayed_frames(x4->enc);
    return true;
}

bool ff_vive_xo_opaque(uint64_t job, uint64_t count, uint64_t *ok)
{
    XCO_CONTEXT;
    x4->nb_reordered_opaque = count;
    x4->reordered_opaque = av_calloc(count, sizeof(*x4->reordered_opaque));
    *ok = x4->reordered_opaque != NULL;
    return true;
}

bool ff_vive_xo_reset_opaque(uint64_t job)
{
    XCO_CONTEXT;
    x4->nb_reordered_opaque = 0;
    return true;
}

#undef XCO_CONTEXT
static av_cold int X264_init(AVCodecContext *avctx)
{
    uint64_t status;
    av_assert0(vive_x264_configure((uintptr_t)avctx, (uint32_t)AVERROR(EINVAL), (uint32_t)AVERROR(ENOMEM),
        (uint32_t)AVERROR_EXTERNAL, X264_BUILD, XCO_BAD_ALLOC, &status));
    return (int32_t)status;
}
