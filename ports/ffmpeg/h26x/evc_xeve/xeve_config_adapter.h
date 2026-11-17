/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_xeve_config.h>

typedef struct FFViveXeveConfig {
    AVCodecContext *av;
    XeveContext *x;
    const AVDictionaryEntry *option;
} FFViveXeveConfig;

static inline FFViveXeveConfig *xeve_cfg(uint64_t job)
{
    return (FFViveXeveConfig *)(uintptr_t)job;
}

bool ff_vive_xeve_cfg_limits(uint64_t job, uint64_t *size, uint64_t *nomem, uint64_t *invalid, uint64_t *external)
{
    *size = MAX_BS_BUF;
    *nomem = (uint32_t)AVERROR(ENOMEM);
    *invalid = (uint32_t)AVERROR(EINVAL);
    *external = (uint32_t)AVERROR_EXTERNAL;
    return true;
}

bool ff_vive_xeve_cfg_allocate(uint64_t job, uint64_t size, uint64_t *allocated)
{
    XeveContext *x = xeve_cfg(job)->x;
    void *buf = av_malloc(size);
    *allocated = !!buf;
    if (buf) {
        x->bitb.addr = buf;
        x->bitb.bsize = size;
    }
    return true;
}

bool ff_vive_xeve_cfg_defaults(uint64_t job, uint64_t *rc, uint64_t *w, uint64_t *h,
                               uint64_t *num, uint64_t *den, uint64_t *depth)
{
    XEVE_PARAM *p = &xeve_cfg(job)->x->cdsc.param;
    *rc = (uint32_t)xeve_param_default(p);
    *w = p->w;
    *h = p->h;
    *num = p->fps.num;
    *den = p->fps.den;
    *depth = p->codec_bit_depth;
    return true;
}

bool ff_vive_xeve_cfg_video(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *num, uint64_t *den,
                            uint64_t *keyint, uint64_t *bframes)
{
    AVCodecContext *av = xeve_cfg(job)->av;
    *w = av->width;
    *h = av->height;
    *num = av->framerate.num;
    *den = av->framerate.den;
    *keyint = av->gop_size;
    *bframes = av->max_b_frames;
    return true;
}

bool ff_vive_xeve_cfg_set_video(uint64_t job, uint64_t w, uint64_t h, uint64_t num, uint64_t den, uint64_t keyint)
{
    XEVE_PARAM *p = &xeve_cfg(job)->x->cdsc.param;
    p->w = (int)w;
    p->h = (int)h;
    p->fps.num = (int)num;
    p->fps.den = (int)den;
    p->keyint = (int)keyint;
    return true;
}

bool ff_vive_xeve_cfg_rates(uint64_t job, uint64_t *level, uint64_t *buffer, uint64_t *mode,
                            uint64_t *qp, uint64_t *crf, uint64_t *avg, uint64_t *maximum,
                            uint64_t *old_buffer)
{
    FFViveXeveConfig *c = xeve_cfg(job);
    *level = c->av->level;
    *buffer = c->av->rc_buffer_size;
    *mode = c->x->rc_mode;
    *qp = c->x->qp;
    *crf = c->x->crf;
    *avg = c->av->bit_rate;
    *maximum = c->av->rc_max_rate;
    *old_buffer = c->x->cdsc.param.vbv_bufsize;
    return true;
}

bool ff_vive_xeve_cfg_set_rate_mode(uint64_t job, uint64_t bframes, uint64_t level, uint64_t buffer, uint64_t mode)
{
    XEVE_PARAM *p = &xeve_cfg(job)->x->cdsc.param;
    p->bframes = (int)bframes;
    p->level_idc = (int)level;
    p->vbv_bufsize = (int)buffer;
    p->rc_type = (int)mode;
    return true;
}

#define FF_XEVE_CFG_RATE(member) \
    bool ff_vive_xeve_cfg_set_##member(uint64_t job, uint64_t value) \
    { xeve_cfg(job)->x->cdsc.param.member = (int)value; return true; }
FF_XEVE_CFG_RATE(qp)
FF_XEVE_CFG_RATE(bitrate)
FF_XEVE_CFG_RATE(crf)
#undef FF_XEVE_CFG_RATE

bool ff_vive_xeve_cfg_threads(uint64_t job, uint64_t *threads, uint64_t *maximum)
{
    *threads = xeve_cfg(job)->av->thread_count;
    *maximum = XEVE_MAX_THREADS;
    return true;
}
bool ff_vive_xeve_cfg_cpu_count(uint64_t job, uint64_t *count)
{
    *count = av_cpu_count();
    return true;
}
bool ff_vive_xeve_cfg_pixel(uint64_t job, uint64_t *format, uint64_t *yuv8, uint64_t *yuv10,
                            uint64_t *color420, uint64_t *unknown, uint64_t *big)
{
    *format = xeve_cfg(job)->av->pix_fmt;
    *yuv8 = AV_PIX_FMT_YUV420P;
    *yuv10 = AV_PIX_FMT_YUV420P10;
    *color420 = XEVE_CF_YCBCR420;
    *unknown = XEVE_CF_UNKNOWN;
    *big = AV_HAVE_BIGENDIAN;
    return true;
}
bool ff_vive_xeve_cfg_space(uint64_t format, uint64_t depth, uint64_t big, uint64_t *packed)
{
    *packed = XEVE_CS_SET(format, depth, big);
    return true;
}
bool ff_vive_xeve_cfg_set_codec(uint64_t job, uint64_t workers, uint64_t color, uint64_t cs, uint64_t size)
{
    XeveContext *x = xeve_cfg(job)->x;
    x->color_format = color;
    x->cdsc.param.threads = workers;
    x->cdsc.param.cs = cs;
    x->cdsc.max_bs_buf_size = size;
    return true;
}

bool ff_vive_xeve_cfg_preset(uint64_t job, uint64_t *rc)
{
    XeveContext *x = xeve_cfg(job)->x;
    *rc = (uint32_t)xeve_param_ppt(&x->cdsc.param, x->profile_id, x->preset_id, x->tune_id);
    return true;
}
bool ff_vive_xeve_cfg_check(uint64_t job, uint64_t *rc)
{
    *rc = (uint32_t)xeve_param_check(&xeve_cfg(job)->x->cdsc.param);
    return true;
}
bool ff_vive_xeve_cfg_next_option(uint64_t job, uint64_t *found)
{
    FFViveXeveConfig *c = xeve_cfg(job);
    c->option = av_dict_iterate(c->x->xeve_params, c->option);
    *found = !!c->option;
    return true;
}
bool ff_vive_xeve_cfg_parse_option(uint64_t job, uint64_t *rc)
{
    FFViveXeveConfig *c = xeve_cfg(job);
    *rc = (uint32_t)xeve_param_parse(&c->x->cdsc.param, c->option->key, c->option->value);
    return true;
}
bool ff_vive_xeve_cfg_create(uint64_t job, uint64_t *created)
{
    XeveContext *x = xeve_cfg(job)->x;
    x->id = xeve_create(&x->cdsc, NULL);
    *created = !!x->id;
    return true;
}
bool ff_vive_xeve_cfg_feature(uint64_t job, uint64_t signature, uint64_t size, uint64_t *rc, uint64_t *next)
{
    XeveContext *x = xeve_cfg(job)->x;
    int n = (int)size;
    *rc = (uint32_t)xeve_config(x->id, signature ? XEVE_CFG_SET_USE_PIC_SIGNATURE : XEVE_CFG_SET_SEI_CMD,
                                signature ? &x->hash : &x->sei_info, &n);
    *next = n;
    return true;
}
bool ff_vive_xeve_cfg_shifts(uint64_t job, uint64_t *rc, uint64_t *horizontal, uint64_t *vertical)
{
    int sx = 0, sy = 0;
    *rc = (uint32_t)av_pix_fmt_get_chroma_sub_sample(xeve_cfg(job)->av->pix_fmt, &sx, &sy);
    *horizontal = sx;
    *vertical = sy;
    return true;
}
bool ff_vive_xeve_cfg_image(uint64_t job, uint64_t cs, uint64_t planes)
{
    XEVE_IMGB *img = &xeve_cfg(job)->x->imgb;
    img->cs = cs;
    img->np = planes;
    return true;
}
bool ff_vive_xeve_cfg_plane(uint64_t job, uint64_t i, uint64_t width, uint64_t height)
{
    XEVE_IMGB *img = &xeve_cfg(job)->x->imgb;
    img->x[i] = img->y[i] = 0;
    img->w[i] = img->aw[i] = (int)width;
    img->h[i] = img->ah[i] = (int)height;
    return true;
}
bool ff_vive_xeve_cfg_encoding(uint64_t job)
{
    xeve_cfg(job)->x->state = STATE_ENCODING;
    return true;
}

bool ff_vive_xeve_cfg_note(uint64_t job, uint64_t event)
{
    FFViveXeveConfig *c = xeve_cfg(job);
    static const char *const messages[] = {
        [0] = "Cannot allocate bitstream buffer\n", [1] = "Cannot set_default parameter\n",
        [6] = "Cannot get configuration\n", [7] = "Invalid configuration\n",
        [9] = "Cannot create XEVE encoder\n", [10] = "Failed to set config for sei command info messages\n",
        [11] = "Failed to set config for picture signature\n", [12] = "Cannot set extra configuration\n",
        [13] = "Failed to get  chroma shift\n",
    };
    switch (event) {
    case 2:
        av_log(c->av, AV_LOG_ERROR, "Incorrect value for maximum number of B frames: (%d) \n"
               "Acceptable values for bf option (maximum number of B frames) are 0,1,3,7 or 15\n", c->av->max_b_frames);
        break;
    case 3:
        av_log(c->av, AV_LOG_ERROR, "Not supported bitrate bit_rate and rc_max_rate > %d000\n", INT_MAX);
        break;
    case 4:
        av_log(c->av, AV_LOG_ERROR, "Not supported rate control type: %d\n", c->x->rc_mode);
        break;
    case 5:
        av_log(c->av, AV_LOG_ERROR, "Cannot set profile(%d), preset(%d), tune(%d)\n",
               c->x->profile_id, c->x->preset_id, c->x->tune_id);
        break;
    case 8:
        av_log(c->av, AV_LOG_WARNING, "Error parsing option '%s = %s'.\n", c->option->key, c->option->value);
        break;
    default:
        av_log(c->av, AV_LOG_ERROR, "%s", messages[event]);
    }
    return true;
}

static av_cold int libxeve_init(AVCodecContext *avctx)
{
    FFViveXeveConfig c = { .av = avctx, .x = avctx->priv_data };
    uint64_t result;
    return vive_evc_xeve_init((uintptr_t)&c, &result) ? (int32_t)result : AVERROR_BUG;
}
