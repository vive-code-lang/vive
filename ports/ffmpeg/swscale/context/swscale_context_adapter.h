/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_context.h>

/* On inline-MMXEXT builds the segmented provider also replaces the filter JIT. */
#if defined(CONFIG_LIBVIVE_SWSCALE_GRID) && CONFIG_LIBVIVE_SWSCALE_GRID && \
    defined(CONFIG_LIBVIVE_SWSCALE_CASCADE) && CONFIG_LIBVIVE_SWSCALE_CASCADE && \
    defined(CONFIG_LIBVIVE_SWSCALE_SETUP) && CONFIG_LIBVIVE_SWSCALE_SETUP && \
    (!HAVE_MMXEXT_INLINE || (defined(CONFIG_LIBVIVE_SWSCALE_FAST_BILINEAR) && CONFIG_LIBVIVE_SWSCALE_FAST_BILINEAR))
#define VIVE_SWS_SINGLE_CONTEXT
static int swc_single_context(SwsContext *, SwsFilter *, SwsFilter *);
#endif
#include "libavutil/intfloat.h"

typedef struct SwcFilters {
    SwsFilter *src, *dst;
} SwcFilters;

typedef struct SwcRequest {
    uint64_t key[9];
    SwcFilters filters;
} SwcRequest;

static SwsContext *swc_public(uint64_t handle) { return (SwsContext *)(uintptr_t)handle; }
static SwsInternal *swc_internal(uint64_t handle) { return sws_internal(swc_public(handle)); }

bool ff_vive_swc_storage(uint64_t *out)
{
    SwsInternal *c = av_mallocz(sizeof(*c) + SWSINTERNAL_ADDITIONAL_ASM_SIZE);
    *out = (uintptr_t)(c ? &c->opts : NULL);
    return true;
}

bool ff_vive_swc_option_defaults(uint64_t handle)
{
    SwsContext *s = swc_public(handle);
    s->av_class = &ff_sws_context_class;
    av_opt_set_defaults(s);
    return true;
}

bool ff_vive_swc_initialize_warnings(uint64_t handle)
{
    SwsInternal *c = swc_internal(handle);
    atomic_init(&c->stride_unaligned_warned, 0);
    atomic_init(&c->data_unaligned_warned, 0);
    return true;
}

bool ff_vive_swc_release(uint64_t handle)
{
    sws_freeContext(swc_public(handle));
    return true;
}

bool ff_vive_swc_option_copy(uint64_t target, uint64_t source)
{
    av_opt_copy(swc_public(target), swc_public(source));
    return true;
}

bool ff_vive_swc_install(uint64_t handle, uint64_t request)
{
    SwsContext *s = swc_public(handle);
    const SwcRequest *r = (const SwcRequest *)(uintptr_t)request;
    s->src_w = (int)r->key[0]; s->src_h = (int)r->key[1]; s->src_format = (int)r->key[2];
    s->dst_w = (int)r->key[3]; s->dst_h = (int)r->key[4]; s->dst_format = (int)r->key[5];
    s->flags = r->key[6];
    s->scaler_params[0] = av_int2double(r->key[7]);
    s->scaler_params[1] = av_int2double(r->key[8]);
    return true;
}

bool ff_vive_swc_initialize(uint64_t handle, uint64_t request, uint64_t *code)
{
    const SwcRequest *r = (const SwcRequest *)(uintptr_t)request;
    *code = (uint32_t)sws_init_context(swc_public(handle), r->filters.src, r->filters.dst);
    return true;
}

static SwcRequest swc_request(int sw, int sh, enum AVPixelFormat sf, int dw, int dh,
                              enum AVPixelFormat df, int flags, SwsFilter *src, SwsFilter *dst,
                              const double *param)
{
    return (SwcRequest){
        .key = { (uint32_t)sw, (uint32_t)sh, (uint32_t)sf, (uint32_t)dw, (uint32_t)dh,
                 (uint32_t)df, (uint32_t)flags, av_double2int(param ? param[0] : SWS_PARAM_DEFAULT),
                 av_double2int(param ? param[1] : SWS_PARAM_DEFAULT) },
        .filters = { src, dst },
    };
}

static SwsContext *swc_construct(const SwcRequest *request)
{
    uint64_t handle;
    av_assert0(vive_swc_construct((uintptr_t)request, &handle));
    return swc_public(handle);
}

static SwsContext *swc_configure(int sw, int sh, enum AVPixelFormat sf, int dw, int dh,
                                 enum AVPixelFormat df, int flags, const double *params)
{
    SwcRequest request = swc_request(sw, sh, sf, dw, dh, df, flags, NULL, NULL, params);
    return swc_construct(&request);
}

static SwsContext *swc_open(SwsContext *old, int sw, int sh, enum AVPixelFormat sf,
                            int dw, int dh, enum AVPixelFormat df, int flags,
                            SwsFilter *src_filter, SwsFilter *dst_filter, const double *param)
{
    uint64_t cached[9] = {0}, result;
    SwcRequest request = swc_request(sw, sh, sf, dw, dh, df, flags, src_filter, dst_filter, param);
    if (old) {
        cached[0] = (uint32_t)old->src_w; cached[1] = (uint32_t)old->src_h;
        cached[2] = (uint32_t)old->src_format; cached[3] = (uint32_t)old->dst_w;
        cached[4] = (uint32_t)old->dst_h; cached[5] = (uint32_t)old->dst_format;
        cached[6] = (uint32_t)old->flags; cached[7] = av_double2int(old->scaler_params[0]);
        cached[8] = av_double2int(old->scaler_params[1]);
    }
    av_assert0(vive_swc_open((uintptr_t)old, (uintptr_t)&request, (const uint8_t *)cached,
                             sizeof(cached), (const uint8_t *)request.key, sizeof(request.key),
                             HAVE_BIGENDIAN, &result));
    return swc_public(result);
}

bool ff_vive_swc_frames(uint64_t handle, uint64_t *ready)
{
    SwsInternal *c = swc_internal(handle);
    c->is_legacy_init = 1;
    c->frame_src = av_frame_alloc();
    c->frame_dst = av_frame_alloc();
    *ready = c->frame_src && c->frame_dst;
    return true;
}

bool ff_vive_swc_rgb_once(uint64_t *failed)
{
    static AVOnce init = AV_ONCE_INIT;
    *failed = ff_thread_once(&init, ff_sws_rgb2rgb_init) != 0;
    return true;
}

bool ff_vive_swc_jpeg_format(uint64_t handle, uint64_t side, uint64_t *changed)
{
    SwsContext *s = swc_public(handle);
    int *format = side ? &s->dst_format : &s->src_format;
    int *range = side ? &s->dst_range : &s->src_range;
    int old = *format;
    *range |= handle_jpeg(format);
    *changed = old != *format;
    return true;
}

bool ff_vive_swc_deprecated(uint64_t handle)
{
    av_log(swc_internal(handle), AV_LOG_WARNING, "deprecated pixel format used, make sure you did set range correctly\n");
    return true;
}

bool ff_vive_swc_threads(uint64_t handle, uint64_t *count)
{
    *count = (uint32_t)swc_public(handle)->threads;
    return true;
}

bool ff_vive_swc_start_threads(uint64_t handle, uint64_t *code)
{
    SwsInternal *c = swc_internal(handle);
    *code = (uint32_t)avpriv_slicethread_create(&c->slicethread, &c->opts, ff_sws_slice_worker,
                                                NULL, c->opts.threads);
    return true;
}

bool ff_vive_swc_set_threads(uint64_t handle, uint64_t count)
{
    swc_public(handle)->threads = (int)count;
    return true;
}

bool ff_vive_swc_slice_storage(uint64_t handle, uint64_t count, uint64_t *ready)
{
    SwsInternal *c = swc_internal(handle);
    c->slice_ctx = av_calloc(count, sizeof(*c->slice_ctx));
    c->slice_err = av_calloc(count, sizeof(*c->slice_err));
    *ready = c->slice_ctx && c->slice_err;
    return true;
}

bool ff_vive_swc_new_slice(uint64_t handle, uint64_t i, uint64_t *address)
{
    SwsInternal *c = swc_internal(handle);
    SwsContext *slice = c->slice_ctx[i] = sws_alloc_context();
    if (slice) {
        sws_internal(slice)->parent = &c->opts;
        c->nb_slice_ctx++;
    }
    *address = (uintptr_t)slice;
    return true;
}

bool ff_vive_swc_copy_slice_options(uint64_t slice, uint64_t parent, uint64_t *code)
{
    *code = (uint32_t)av_opt_copy(swc_public(slice), swc_public(parent));
    return true;
}

bool ff_vive_swc_init_single(uint64_t handle, uint64_t filters, uint64_t *code)
{
    const SwcFilters *f = (const SwcFilters *)(uintptr_t)filters;
    *code = (uint32_t)ff_sws_init_single_context(swc_public(handle), f->src, f->dst);
    return true;
}

bool ff_vive_swc_serial_dither(uint64_t slice, uint64_t *yes)
{
    *yes = swc_public(slice)->dither == SWS_DITHER_ED;
    return true;
}

bool ff_vive_swc_report_serial(uint64_t handle)
{
    av_log(swc_internal(handle), AV_LOG_VERBOSE,
           "Error-diffusion dither is in use, scaling will be single-threaded.");
    return true;
}

static int swc_init(SwsContext *s, SwsFilter *src, SwsFilter *dst)
{
    SwcFilters filters = { src, dst };
    uint64_t code;
    av_assert0(vive_swc_init((uintptr_t)s, (uintptr_t)&filters, (uint32_t)AVERROR(ENOSYS),
                             (uint32_t)AVERROR(ENOMEM), (uint32_t)AVERROR_UNKNOWN, &code));
    return (int)code;
}

bool ff_vive_swc_initial_colors(uint64_t ctx, uint64_t *contrast, uint64_t *sat, uint64_t *depth)
{
    SwsInternal *c = swc_internal(ctx);
    *contrast = (uint32_t)c->contrast; *sat = (uint32_t)c->saturation;
    *depth = (uint32_t)c->dstFormatBpp; return true;
}

bool ff_vive_swc_default_colors(uint64_t ctx)
{
    SwsContext *s = swc_public(ctx);
    const int *defaults = ff_yuv2rgb_coeffs[SWS_CS_DEFAULT];
    sws_setColorspaceDetails(s, defaults, s->src_range, defaults, s->dst_range, 0, 1 << 16, 1 << 16);
    return true;
}

bool ff_vive_swc_pixel_formats(uint64_t ctx, uint64_t *src, uint64_t *dst, uint64_t *zero)
{
    SwsInternal *c = swc_internal(ctx);
    *src = (uint32_t)c->opts.src_format; *dst = (uint32_t)c->opts.dst_format;
    *zero = c->src0Alpha; return true;
}

bool ff_vive_swc_disable_blend(uint64_t ctx)
{
    swc_public(ctx)->alpha_blend = SWS_ALPHA_BLEND_NONE; return true;
}

bool ff_vive_swc_endian(uint64_t fmt, uint64_t *supported, uint64_t *other)
{
    *supported = !!sws_isSupportedEndiannessConversion((int)fmt);
    *other = (uint32_t)av_pix_fmt_swap_endianness((int)fmt);
    return true;
}

bool ff_vive_swc_supports(uint64_t fmt, uint64_t output, uint64_t *supported)
{
    *supported = output ? !!sws_isSupportedOutput((int)fmt) : !!sws_isSupportedInput((int)fmt);
    return true;
}

bool ff_vive_swc_flags(uint64_t ctx, uint64_t value)
{
    swc_public(ctx)->flags = (int)value; return true;
}

bool ff_vive_swc_report_invalid(uint64_t ctx, uint64_t reason, uint64_t value)
{
    SwsInternal *c = swc_internal(ctx);
    switch (reason) {
    case 0: av_log(c, AV_LOG_ERROR, "%s is not supported as input pixel format\n", av_get_pix_fmt_name((int)value)); break;
    case 1: av_log(c, AV_LOG_ERROR, "%s is not supported as output pixel format\n", av_get_pix_fmt_name((int)value)); break;
    case 2: av_log(c, AV_LOG_ERROR, "Exactly one scaler algorithm must be chosen, got %X\n", (unsigned)value); break;
    case 3: av_log(c, AV_LOG_ERROR, "%dx%d -> %dx%d is invalid scaling dimension\n",
                   c->opts.src_w,c->opts.src_h,c->opts.dst_w,c->opts.dst_h); break;
    }
    return true;
}

static int swc_preflight(SwsInternal *c, int flags, int sw, int sh, int dw, int dh)
{
    uint64_t code;
    av_assert0(vive_swc_preflight((uintptr_t)&c->opts, (uint32_t)flags, (uint32_t)sw, (uint32_t)sh,
                                  (uint32_t)dw, (uint32_t)dh, (uint32_t)AVERROR(EINVAL), &code));
    return (int)code;
}
