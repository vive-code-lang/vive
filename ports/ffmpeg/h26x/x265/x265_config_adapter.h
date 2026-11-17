/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libx265 field and external API bindings, Copyright 2013–2014 Derek Buitenhuis.
 */
#include "libavutil/intfloat.h"
#include "vive_x265_config.h"

typedef struct FFViveX265Config {
    AVCodecContext *av;
    libx265Context *x;
    const AVPixFmtDescriptor *desc;
    const AVDictionaryEntry *option;
    const AVFrameSideData *cll, *mdcv;
    AVCPBProperties *cpb;
    x265_nal *headers;
    int sar[2];
    int64_t display[10];
    char text[256];
    uint64_t number[13];
} FFViveX265Config;

static inline FFViveX265Config *vx265_cfg(uint64_t job)
{
    return (FFViveX265Config *)(uintptr_t)job;
}

static const char *const vx265_keys[] = {
    "qp", "qpmin", "qpmax", "qpstep", "qblur", "qcomp", "ipratio", "pbratio",
    "keyint", "min-keyint", "bframes", "ref", "crf", "pass"
};

bool ff_vx265_errors(uint64_t job, uint64_t *invalid, uint64_t *data, uint64_t *nomem,
                    uint64_t *bug, uint64_t *unsupported, uint64_t *bad_name, uint64_t *bad_value)
{
    *invalid = (int64_t)AVERROR(EINVAL);
    *data = (int64_t)AVERROR_INVALIDDATA;
    *nomem = (int64_t)AVERROR(ENOMEM);
    *bug = (int64_t)AVERROR_BUG;
    *unsupported = (int64_t)AVERROR(ENOTSUP);
    *bad_name = (int64_t)X265_PARAM_BAD_NAME;
    *bad_value = (int64_t)X265_PARAM_BAD_VALUE;
    return true;
}

bool ff_vx265_descriptor(uint64_t job, uint64_t *depth, uint64_t *cw, uint64_t *ch,
                         uint64_t *components, uint64_t *rgb, uint64_t *alpha, uint64_t *format,
                         uint64_t *j420, uint64_t *j422, uint64_t *j444)
{
    FFViveX265Config *c = vx265_cfg(job);
    const AVPixFmtDescriptor *d = c->desc;
    *depth = d->comp[0].depth;
    *cw = d->log2_chroma_w; *ch = d->log2_chroma_h;
    *components = d->nb_components;
    *rgb = !!(d->flags & AV_PIX_FMT_FLAG_RGB);
    *alpha = !!(d->flags & AV_PIX_FMT_FLAG_ALPHA);
    *format = c->av->pix_fmt;
    *j420 = AV_PIX_FMT_YUVJ420P; *j422 = AV_PIX_FMT_YUVJ422P; *j444 = AV_PIX_FMT_YUVJ444P;
    return true;
}

bool ff_vx265_bind_api(uint64_t job, uint64_t depth, uint64_t *found)
{
    libx265Context *x = vx265_cfg(job)->x;
    x->api = x265_api_get(depth);
    *found = x->api != NULL;
    return true;
}

bool ff_vx265_allocate_params(uint64_t job, uint64_t *found)
{
    libx265Context *x = vx265_cfg(job)->x;
    x->params = x->api->param_alloc();
    *found = x->params != NULL;
    return true;
}

bool ff_vx265_apply_preset(uint64_t job, uint64_t *rc)
{
    libx265Context *x = vx265_cfg(job)->x;
    *rc = (int64_t)x->api->param_default_preset(x->params, x->preset, x->tune);
    return true;
}

bool ff_vx265_library_build(uint64_t job, uint64_t *build)
{
    *build = vx265_cfg(job)->x->api->api_build_number;
    return true;
}

bool ff_vx265_video(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *workers, uint64_t *flags,
                    uint64_t *fn, uint64_t *fd, uint64_t *tn, uint64_t *td)
{
    const AVCodecContext *a = vx265_cfg(job)->av;
    *w = a->width; *h = a->height; *workers = a->thread_count; *flags = (uint32_t)a->flags;
    *fn = a->framerate.num; *fd = a->framerate.den;
    *tn = a->time_base.num; *td = a->time_base.den;
    return true;
}

bool ff_vx265_get_verbosity(uint64_t job, uint64_t *base, uint64_t *offset)
{
    *base = av_log_get_level();
    *offset = vx265_cfg(job)->av->log_level_offset;
    return true;
}

bool ff_vx265_set_video(uint64_t job, uint64_t w, uint64_t h, uint64_t workers, uint64_t n,
                        uint64_t d, uint64_t psnr, uint64_t open_gop, uint64_t log)
{
    static const int levels[] = { X265_LOG_NONE, X265_LOG_ERROR, X265_LOG_WARNING,
                                  X265_LOG_INFO, X265_LOG_DEBUG, X265_LOG_FULL };
    x265_param *p = vx265_cfg(job)->x->params;
    p->logLevel = levels[log];
    p->frameNumThreads = workers;
    p->fpsNum = n; p->fpsDenom = d;
    p->sourceWidth = w; p->sourceHeight = h;
    p->bEnablePsnr = psnr; p->bOpenGOP = open_gop;
    return true;
}

bool ff_vx265_set_ctu(uint64_t job, uint64_t size)
{
    vx265_cfg(job)->x->params->maxCUSize = size;
    return true;
}

bool ff_vx265_color(uint64_t job, uint64_t *range, uint64_t *pri, uint64_t *trc,
                    uint64_t *matrix, uint64_t *location)
{
    const AVCodecContext *a = vx265_cfg(job)->av;
    *range = a->color_range; *pri = a->color_primaries; *trc = a->color_trc;
    *matrix = a->colorspace; *location = a->chroma_sample_location;
    return true;
}

bool ff_vx265_signal_range(uint64_t job, uint64_t full)
{
    x265_param *p = vx265_cfg(job)->x->params;
    p->vui.bEnableVideoSignalTypePresentFlag = 1;
    p->vui.bEnableVideoFullRangeFlag = full;
    return true;
}

bool ff_vx265_color_description(uint64_t job, uint64_t pri, uint64_t trc, uint64_t matrix)
{
    x265_param *p = vx265_cfg(job)->x->params;
    p->vui.bEnableColorDescriptionPresentFlag = 1;
    p->vui.colorPrimaries = pri; p->vui.transferCharacteristics = trc; p->vui.matrixCoeffs = matrix;
    return true;
}

bool ff_vx265_preferred_transfer(uint64_t job, uint64_t trc)
{
#if X265_BUILD >= 159
    vx265_cfg(job)->x->params->preferredTransferCharacteristics = trc;
#endif
    return true;
}

bool ff_vx265_location_present(uint64_t job, uint64_t enabled)
{
    vx265_cfg(job)->x->params->vui.bEnableChromaLocInfoPresentFlag = enabled;
    return true;
}

bool ff_vx265_chroma_location(uint64_t job, uint64_t location)
{
    x265_param *p = vx265_cfg(job)->x->params;
    p->vui.chromaSampleLocTypeTopField = p->vui.chromaSampleLocTypeBottomField = location;
    return true;
}

bool ff_vx265_parse_sar(uint64_t job, uint64_t n, uint64_t d, uint64_t limit, uint64_t *rc)
{
    FFViveX265Config *c = vx265_cfg(job);
    char sar[12];
    av_reduce(&c->sar[0], &c->sar[1], n, d, limit);
    snprintf(sar, sizeof(sar), "%d:%d", c->sar[0], c->sar[1]);
    *rc = (int64_t)c->x->api->param_parse(c->x->params, "sar", sar);
    return true;
}

bool ff_vx265_sar(uint64_t job, uint64_t *n, uint64_t *d)
{
    AVRational sar = vx265_cfg(job)->av->sample_aspect_ratio;
    *n = sar.num; *d = sar.den;
    return true;
}

bool ff_vx265_rgb_matrix(uint64_t job)
{
    x265_param *p = vx265_cfg(job)->x->params;
    p->vui.matrixCoeffs = AVCOL_SPC_RGB;
    p->vui.bEnableVideoSignalTypePresentFlag = p->vui.bEnableColorDescriptionPresentFlag = 1;
    return true;
}

bool ff_vx265_color_space(uint64_t job, uint64_t csp)
{
    static const int space[] = { X265_CSP_I400, X265_CSP_I420, X265_CSP_I422, X265_CSP_I444 };
    vx265_cfg(job)->x->params->internalCsp = space[csp];
    return true;
}

bool ff_vx265_metadata(uint64_t job, uint64_t *cll, uint64_t *mdcv)
{
    FFViveX265Config *c = vx265_cfg(job);
    c->cll = av_frame_side_data_get(c->av->decoded_side_data, c->av->nb_decoded_side_data, AV_FRAME_DATA_CONTENT_LIGHT_LEVEL);
    c->mdcv = av_frame_side_data_get(c->av->decoded_side_data, c->av->nb_decoded_side_data, AV_FRAME_DATA_MASTERING_DISPLAY_METADATA);
    *cll = c->cll != NULL; *mdcv = c->mdcv != NULL;
    return true;
}

bool ff_vx265_store_cll(uint64_t job)
{
    FFViveX265Config *c = vx265_cfg(job);
    const AVContentLightMetadata *m = (const AVContentLightMetadata *)c->cll->data;
    c->x->params->maxCLL = m->MaxCLL;
    c->x->params->maxFALL = m->MaxFALL;
    return true;
}

bool ff_vx265_display_component(uint64_t job, uint64_t dest, uint64_t source, uint64_t scale)
{
    FFViveX265Config *c = vx265_cfg(job);
    const AVMasteringDisplayMetadata *m = (const AVMasteringDisplayMetadata *)c->mdcv->data;
    const AVRational *const field[] = {
        &m->display_primaries[0][0], &m->display_primaries[0][1],
        &m->display_primaries[1][0], &m->display_primaries[1][1],
        &m->display_primaries[2][0], &m->display_primaries[2][1],
        &m->white_point[0], &m->white_point[1], &m->max_luminance, &m->min_luminance,
    };
    c->display[dest] = av_rescale_q(1, *field[source], (AVRational){1, (int)scale});
    return true;
}

bool ff_vx265_parse_display(uint64_t job, uint64_t *rc)
{
    FFViveX265Config *c = vx265_cfg(job);
    const int64_t *m = c->display;
    snprintf(c->text, sizeof(c->text),
             "G(%"PRId64",%"PRId64")B(%"PRId64",%"PRId64")R(%"PRId64",%"PRId64")"
             "WP(%"PRId64",%"PRId64")L(%"PRId64",%"PRId64")",
             m[0],m[1],m[2],m[3],m[4],m[5],m[6],m[7],m[8],m[9]);
    *rc = (int64_t)c->x->api->param_parse(c->x->params, "master-display", c->text);
    return true;
}

bool ff_vx265_numbers(uint64_t job, uint64_t key, uint64_t *bits)
{
    *bits = vx265_cfg(job)->number[key];
    return true;
}

bool ff_vx265_parse_int(uint64_t job, uint64_t key, uint64_t value, uint64_t *rc)
{
    FFViveX265Config *c = vx265_cfg(job);
    snprintf(c->text, sizeof(c->text), "%d", (int)value);
    *rc = (int64_t)c->x->api->param_parse(c->x->params, vx265_keys[key], c->text);
    return true;
}

bool ff_vx265_parse_float(uint64_t job, uint64_t key, uint64_t bits, uint64_t capacity, uint64_t *rc)
{
    FFViveX265Config *c = vx265_cfg(job);
    snprintf(c->text, capacity, "%2.2f", av_int2float(bits));
    *rc = (int64_t)c->x->api->param_parse(c->x->params, vx265_keys[key], c->text);
    return true;
}

bool ff_vx265_rate_values(uint64_t job, uint64_t *rate, uint64_t *buffer, uint64_t *max)
{
    const AVCodecContext *av = vx265_cfg(job)->av;
    *rate = av->bit_rate; *buffer = av->rc_buffer_size; *max = av->rc_max_rate;
    return true;
}

bool ff_vx265_abr(uint64_t job, uint64_t kbps)
{
    x265_param *p = vx265_cfg(job)->x->params;
    p->rc.bitrate = kbps;
    p->rc.rateControlMode = X265_RC_ABR;
    return true;
}

bool ff_vx265_vbv(uint64_t job, uint64_t size, uint64_t max, uint64_t *stored_size, uint64_t *stored_max, uint64_t *stored_rate)
{
    x265_param *p = vx265_cfg(job)->x->params;
    p->rc.vbvBufferSize = size; p->rc.vbvMaxBitrate = max;
    *stored_size = p->rc.vbvBufferSize; *stored_max = p->rc.vbvMaxBitrate; *stored_rate = p->rc.bitrate;
    return true;
}

bool ff_vx265_allocate_cpb(uint64_t job, uint64_t *found)
{
    FFViveX265Config *c = vx265_cfg(job);
    c->cpb = ff_encode_add_cpb_side_data(c->av);
    *found = c->cpb != NULL;
    return true;
}
bool ff_vx265_set_cpb(uint64_t job, uint64_t size, uint64_t max, uint64_t average)
{
    AVCPBProperties *p = vx265_cfg(job)->cpb;
    p->buffer_size = size; p->max_bitrate = (int64_t)max; p->avg_bitrate = (int64_t)average;
    return true;
}
bool ff_vx265_repeat_headers(uint64_t job)
{
    vx265_cfg(job)->x->params->bRepeatHeaders = 1;
    return true;
}

bool ff_vx265_next_option(uint64_t job, uint64_t *found)
{
    FFViveX265Config *c = vx265_cfg(job);
    c->option = av_dict_iterate(c->x->x265_opts, c->option);
    *found = c->option != NULL;
    return true;
}
bool ff_vx265_option_key_byte(uint64_t job, uint64_t offset, uint64_t *byte)
{
    *byte = (unsigned char)vx265_cfg(job)->option->key[offset];
    return true;
}
bool ff_vx265_parse_option(uint64_t job, uint64_t *rc)
{
    FFViveX265Config *c = vx265_cfg(job);
    *rc = (int64_t)c->x->api->param_parse(c->x->params, c->option->key, c->option->value);
    return true;
}
bool ff_vx265_controls(uint64_t job, uint64_t *stats, uint64_t *profile)
{
    libx265Context *x = vx265_cfg(job)->x;
    *stats = x->stats != NULL; *profile = x->profile != NULL;
    return true;
}
bool ff_vx265_parse_stats(uint64_t job, uint64_t *rc)
{
    libx265Context *x = vx265_cfg(job)->x;
    *rc = (int64_t)x->api->param_parse(x->params, "stats", x->stats);
    return true;
}

bool ff_vx265_occupancy(uint64_t job, uint64_t *size, uint64_t *initial, uint64_t *fraction)
{
    FFViveX265Config *c = vx265_cfg(job);
    *size = c->x->params->rc.vbvBufferSize;
    *initial = c->av->rc_initial_buffer_occupancy;
    *fraction = av_double2int(c->x->params->rc.vbvBufferInit);
    return true;
}
bool ff_vx265_set_occupancy(uint64_t job, uint64_t bits)
{
    vx265_cfg(job)->x->params->rc.vbvBufferInit = av_int2float(bits);
    return true;
}
bool ff_vx265_profile_apply(uint64_t job, uint64_t *rc)
{
    libx265Context *x = vx265_cfg(job)->x;
    *rc = (int64_t)x->api->param_apply_profile(x->params, x->profile);
    return true;
}
bool ff_vx265_capabilities(uint64_t job, uint64_t *dovi, uint64_t *alpha)
{
    *dovi = X265_BUILD >= 167;
    *alpha = X265_BUILD >= 210 && FF_X265_MAX_LAYERS > 1;
    return true;
}

bool ff_vx265_configure_dovi(uint64_t job, uint64_t *rc, uint64_t *profile, uint64_t *compatibility)
{
#if X265_BUILD >= 167
    FFViveX265Config *c = vx265_cfg(job);
    c->x->dovi.logctx = c->av;
    *rc = (int64_t)ff_dovi_configure(&c->x->dovi, c->av);
    *profile = c->x->dovi.cfg.dv_profile;
    *compatibility = c->x->dovi.cfg.dv_bl_signal_compatibility_id;
#else
    *rc = *profile = *compatibility = 0;
#endif
    return true;
}
bool ff_vx265_set_dovi(uint64_t job, uint64_t profile)
{
#if X265_BUILD >= 167
    vx265_cfg(job)->x->params->dolbyProfile = profile;
#endif
    return true;
}
bool ff_vx265_parse_alpha(uint64_t job, uint64_t *rc)
{
    libx265Context *x = vx265_cfg(job)->x;
    *rc = (int64_t)x->api->param_parse(x->params, "alpha", "1");
    return true;
}

bool ff_vx265_open_encoder(uint64_t job, uint64_t *opened)
{
    libx265Context *x = vx265_cfg(job)->x;
    x->encoder = x->api->encoder_open(x->params);
    *opened = x->encoder != NULL;
    return true;
}
bool ff_vx265_encoder_headers(uint64_t job, uint64_t *size, uint64_t *padding)
{
    FFViveX265Config *c = vx265_cfg(job);
    int count;
    c->av->extradata_size = c->x->api->encoder_headers(c->x->encoder, &c->headers, &count);
    *size = c->av->extradata_size;
    *padding = AV_INPUT_BUFFER_PADDING_SIZE;
    return true;
}
bool ff_vx265_allocate_extra(uint64_t job, uint64_t size, uint64_t *found)
{
    AVCodecContext *av = vx265_cfg(job)->av;
    av->extradata = av_malloc(size);
    *found = av->extradata != NULL;
    return true;
}
bool ff_vx265_install_extra(uint64_t job, uint64_t size, uint64_t total)
{
    FFViveX265Config *c = vx265_cfg(job);
    return vive_x265_header_bytes(c->headers[0].payload, size, c->av->extradata, total);
}
bool ff_vx265_close_encoder(uint64_t job)
{
    libx265_encode_close(vx265_cfg(job)->av);
    return true;
}

bool ff_vx265_choices(uint64_t job, uint64_t group, uint64_t index, uint64_t *entry)
{
    static const char *const *const lists[] = { x265_preset_names, x265_tune_names, x265_profile_names };
    *entry = (uintptr_t)lists[group][index];
    return true;
}

bool ff_vx265_log_choice(uint64_t job, uint64_t entry)
{
    av_log(vx265_cfg(job)->av, AV_LOG_INFO, " %s", (const char *)(uintptr_t)entry);
    return true;
}

/* Variadic diagnostics use the original library/context values and strings. */
bool ff_vx265_config_note(uint64_t job, uint64_t event, uint64_t arg)
{
    FFViveX265Config *c = vx265_cfg(job);
    AVCodecContext *a = c->av;
    libx265Context *x = c->x;
    static const char *const kinds[] = { "presets", "tunes", "profiles" };
    switch (event) {
    case 0:
        av_log(a, AV_LOG_ERROR, "Could not allocate x265 param structure.\n");
        break;
    case 1:
        av_log(a, AV_LOG_ERROR, "Error setting preset/tune %s/%s.\n", x->preset, x->tune);
        break;
    case 2:
        av_log(a, AV_LOG_INFO, "Possible %s:", kinds[arg]);
        break;
    case 3:
        av_log(a, AV_LOG_INFO, "\n");
        break;
    case 4:
        av_log(a, AV_LOG_ERROR, "Image size is too small (%dx%d).\n", x->params->sourceWidth, x->params->sourceHeight);
        break;
    case 5:
        av_log(a, AV_LOG_ERROR, "Invalid SAR: %d:%d.\n", c->sar[0], c->sar[1]);
        break;
    case 6:
        av_log(a, AV_LOG_ERROR, "libx265 version is %d, must be at least 85 for gray encoding.\n", (int)arg);
        break;
    case 7:
        av_log(a, AV_LOG_ERROR, "Pixel format '%s' cannot be mapped to a libx265 CSP!\n", c->desc->name);
        break;
    case 8:
        av_log(a, AV_LOG_ERROR, "Invalid value \"%s\" for param \"master-display\".\n", c->text);
        break;
    case 9:
        av_log(a, AV_LOG_ERROR, "Failed handling side data! (%s)\n", av_err2str((int)arg));
        break;
    case 10:
        av_log(a, AV_LOG_ERROR, "Invalid value %s for param \"%s\".\n", c->text, vx265_keys[arg]);
        break;
    case 11:
        av_log(a, AV_LOG_ERROR, "Invalid crf: %2.2f.\n", x->crf);
        break;
    case 12:
        av_log(a, AV_LOG_WARNING, "Ignoring redundant \"alpha\" option.\n");
        break;
    case 13:
        av_log(a, AV_LOG_ERROR, "Alpha encoding was requested through an unsupported option when no alpha plane is present\n");
        break;
    case 14:
        av_log(a, AV_LOG_WARNING, "Unknown option: %s.\n", c->option->key);
        break;
    case 15:
        av_log(a, AV_LOG_WARNING, "Invalid value for %s: %s.\n", c->option->key, c->option->value);
        break;
    case 16:
        av_log(a, AV_LOG_ERROR, "Invalid value for param \"pass\".\n");
        break;
    case 17:
        av_log(a, AV_LOG_ERROR, "Invalid value \"%s\" for param \"stats\".\n", x->stats);
        break;
    case 18:
        av_log(a, AV_LOG_ERROR, "Invalid or incompatible profile set: %s.\n", x->profile);
        break;
    case 19:
        av_log(a, AV_LOG_ERROR, "Loaded libx265 does not support alpha layer encoding.\n");
        break;
    case 20:
        av_log(a, AV_LOG_ERROR, "Cannot open libx265 encoder.\n");
        break;
    case 21:
        av_log(a, AV_LOG_ERROR, "Cannot encode headers.\n");
        break;
    case 22:
        av_log(a, AV_LOG_ERROR, "Cannot allocate HEVC header of size %d.\n", (int)arg);
        break;
    }
    return true;
}

static av_cold int libx265_encode_init(AVCodecContext *avctx)
{
    libx265Context *x = avctx->priv_data;
    FFViveX265Config c = {
        .av = avctx, .x = x, .desc = av_pix_fmt_desc_get(avctx->pix_fmt),
        .number = { (int64_t)x->cqp, (int64_t)avctx->qmin, (int64_t)avctx->qmax,
                    (int64_t)avctx->max_qdiff, av_float2int(avctx->qblur), av_float2int(avctx->qcompress),
                    av_float2int(avctx->i_quant_factor), av_float2int(avctx->b_quant_factor),
                    (int64_t)avctx->gop_size, (int64_t)avctx->keyint_min, (int64_t)avctx->max_b_frames,
                    (int64_t)avctx->refs, av_float2int(x->crf) },
    };
    uint64_t status;
    av_assert0(vive_x265_config_init((uintptr_t)&c, &status));
    return (int32_t)status;
}
