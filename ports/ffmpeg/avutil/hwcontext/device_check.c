/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avutil.h"
#include "libavutil/buffer.h"
#include "libavutil/dict.h"
#include "libavutil/hwcontext_internal.h"
#include "libavutil/mem.h"

static void word(int x) { fwrite(&x, sizeof(x), 1, stdout); }
static void require(int yes) { if (!yes) abort(); }
struct state { unsigned serial; int flags; };
static unsigned serial;

static int create(AVHWDeviceContext *ctx, const char *name, AVDictionary *opts, int flags)
{
    struct state *s = ctx->hwctx;
    s->serial = ++serial; s->flags = flags;
    word(100 + ctx->type); word(flags); word(name && !strcmp(name, "device")); word(av_dict_count(opts));
    return flags == -1 ? AVERROR(EIO) : 7;
}
static int init(AVHWDeviceContext *ctx)
{
    struct state *s = ctx->hwctx; word(200 + ctx->type); word(s->serial);
    return s->flags == -2 ? AVERROR(EIO) : 0;
}
static void uninit(AVHWDeviceContext *ctx)
{
    struct state *s = ctx->hwctx; word(300 + ctx->type); word(s->serial);
}
static void user_free(AVHWDeviceContext *ctx)
{
    struct state *s = ctx->hwctx; word(400 + ctx->type); word(s->serial); word(ctx->user_opaque == ctx);
}
static int derive(AVHWDeviceContext *dst, AVHWDeviceContext *src, AVDictionary *opts, int flags)
{
    struct state *s = dst->hwctx;
    word(500 + dst->type); word(src->type); word(flags); word(av_dict_count(opts));
    if (flags == -8) return 13;
    if (flags == -7) return AVERROR(EIO);
    if (flags == -3 || (dst->type == AV_HWDEVICE_TYPE_VDPAU && src->type != AV_HWDEVICE_TYPE_CUDA))
        return AVERROR(ENOSYS);
    s->flags = flags; s->serial = ++serial;
    return 0;
}
static int constraints(AVHWDeviceContext *ctx, const void *cfg, AVHWFramesConstraints *c)
{
    word(600 + ctx->type); word(c->min_height); word(c->min_width); word(c->max_width); word(c->max_height);
    word(!c->valid_hw_formats && !c->valid_sw_formats);
    c->valid_hw_formats = av_malloc_array(2, sizeof(*c->valid_hw_formats));
    c->valid_sw_formats = av_malloc_array(2, sizeof(*c->valid_sw_formats));
    if (!c->valid_hw_formats || !c->valid_sw_formats) return AVERROR(ENOMEM);
    c->valid_hw_formats[0] = AV_PIX_FMT_CUDA; c->valid_hw_formats[1] = AV_PIX_FMT_NONE;
    c->valid_sw_formats[0] = AV_PIX_FMT_NV12; c->valid_sw_formats[1] = AV_PIX_FMT_NONE;
    c->min_width = 7;
    return cfg ? 0 : AVERROR(EINVAL);
}
const HWContextType avhw_test_cuda = {
    .type = AV_HWDEVICE_TYPE_CUDA, .name = "CUDA-test", .device_hwctx_size = sizeof(struct state),
    .device_hwconfig_size = 39, .device_create = create, .device_init = init,
    .device_uninit = uninit, .frames_get_constraints = constraints,
};
const HWContextType avhw_test_vaapi = {
    .type = AV_HWDEVICE_TYPE_VAAPI, .name = "VAAPI-test", .device_hwctx_size = sizeof(struct state),
    .device_derive = derive, .device_init = init, .device_uninit = uninit,
};
const HWContextType avhw_test_vdpau = {
    .type = AV_HWDEVICE_TYPE_VDPAU, .name = "VDPAU-test", .device_hwctx_size = sizeof(struct state),
    .device_derive = derive, .device_init = init, .device_uninit = uninit,
};
const HWContextType avhw_test_opencl = { .type = AV_HWDEVICE_TYPE_OPENCL, .name = "OpenCL-test" };

const HWContextType *const avhw_test_backends[] = {
    &avhw_test_vaapi, &avhw_test_opencl, &avhw_test_cuda, &avhw_test_vdpau, NULL,
};

static void identify(AVBufferRef *ref)
{
    AVHWDeviceContext *ctx = (AVHWDeviceContext *)ref->data;
    word(ref->size); word(ctx->type); word(av_buffer_is_writable(ref)); word(av_buffer_get_ref_count(ref));
    word(ctx->hwctx != NULL); word(ctx->av_class->category);
    puts(ctx->av_class->class_name); puts(ctx->av_class->item_name(ctx));
    if (ctx->hwctx) { ctx->free = user_free; ctx->user_opaque = ctx; }
}

int main(void)
{
    AVDictionary *options = NULL;
    AVBufferRef *a = NULL, *b = NULL, *c = NULL, *out = NULL;
    av_dict_set(&options, "sample", "7", 0);
    const char *names[] = { "", "CUDA", "cuda0", "cuda", "cu", "vaapi", "vulkan", "NOT-A-DEVICE", "videotoolbox", "ohcodec" };
    for (unsigned i = 0; i < sizeof(names) / sizeof(*names); i++) word(av_hwdevice_find_type_by_name(names[i]));
    for (int i = -2; i < 40; i++) {
        const char *label = av_hwdevice_get_type_name(i);
        puts(label ? label : "(none)");
        if (label) word(av_hwdevice_find_type_by_name(label));
        word(av_hwdevice_iterate_types(i));
    }
    for (int i = -2; i < 19; i++) {
        out = av_hwdevice_ctx_alloc(i); word(!!out);
        if (out) { identify(out); word(av_hwdevice_ctx_init(out)); }
        av_buffer_unref(&out); out = (void *)(uintptr_t)1;
        word(av_hwdevice_ctx_create(&out, i, "device", options, 4)); word(!!out); av_buffer_unref(&out);
    }
    require(!av_hwdevice_ctx_create(&a, AV_HWDEVICE_TYPE_CUDA, "device", options, 12));
    identify(a);
    for (int f = -3; f < 1; f++) {
        out = (void *)(uintptr_t)1;
        word(av_hwdevice_ctx_create(&out, AV_HWDEVICE_TYPE_CUDA, NULL, options, f)); word(!!out); av_buffer_unref(&out);
    }
    for (int f = -8; f < 1; f++) {
        out = (void *)(uintptr_t)1;
        word(av_hwdevice_ctx_create_derived_opts(&out, AV_HWDEVICE_TYPE_VAAPI, a, options, f)); word(!!out); av_buffer_unref(&out);
    }
    require(!av_hwdevice_ctx_create_derived_opts(&b, AV_HWDEVICE_TYPE_VAAPI, a, options, 2));
    require(!av_hwdevice_ctx_create_derived(&c, AV_HWDEVICE_TYPE_VDPAU, b, 3));
    identify(b); identify(c);
    for (int i = 0; i < 3; i++) {
        enum AVHWDeviceType t[] = { AV_HWDEVICE_TYPE_VDPAU, AV_HWDEVICE_TYPE_VAAPI, AV_HWDEVICE_TYPE_CUDA };
        AVBufferRef *wanted[] = { c, b, a };
        require(!av_hwdevice_ctx_create_derived(&out, t[i], c, 99));
        require(out->data == wanted[i]->data); word(av_buffer_get_ref_count(wanted[i])); av_buffer_unref(&out);
    }
    for (int i = 0; i < 2; i++) {
        AVBufferRef *ref = i ? b : a;
        void *config = av_hwdevice_hwconfig_alloc(ref); word(!!config);
        if (config) fwrite(config, 1, 39, stdout);
        for (int j = 0; j < 2; j++) {
            AVHWFramesConstraints *limits = av_hwdevice_get_hwframe_constraints(ref, j ? config : NULL); word(!!limits);
            if (limits) { word(limits->min_width); word(limits->valid_hw_formats[0]); word(limits->valid_sw_formats[0]); }
            av_hwframe_constraints_free(&limits); require(!limits);
        }
        av_free(config);
    }
    for (unsigned limit = 0; limit <= 256; limit++) {
        av_max_alloc(limit); out = av_hwdevice_ctx_alloc(AV_HWDEVICE_TYPE_CUDA); word(!!out); av_buffer_unref(&out);
        out = (void *)(uintptr_t)1; word(av_hwdevice_ctx_create_derived(&out, AV_HWDEVICE_TYPE_VDPAU, b, 1));
        word(!!out); av_buffer_unref(&out);
    }
    av_max_alloc(INT_MAX);
    av_buffer_unref(&a); av_buffer_unref(&b); av_buffer_unref(&c); av_dict_free(&options);
    return ferror(stdout);
}
