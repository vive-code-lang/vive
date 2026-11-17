/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Real AVHWFramesContext, AVFrame and buffer pools with two test drivers. */
#include <errno.h>
#include <limits.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avutil.h"
#include "libavutil/hwcontext_internal.h"
#include "libavutil/mem.h"

struct state {
    int tag, initial_result, get_result, map_result, fail_at, gets, internal, limit;
};
static void event(const char *what, int a, int b, int c)
{
    printf("%s %d %d %d\n", what, a, b, c);
}
static void logging(void *opaque, int level, const char *message, va_list ap)
{
    if (level <= AV_LOG_ERROR) vprintf(message, ap);
}
static AVBufferRef *pool_alloc(void *opaque, size_t bytes)
{
    struct state *s = opaque;
    event("pool-allocate", s->tag, bytes, s->gets);
    return av_buffer_alloc(bytes);
}
static void pool_drop(void *opaque)
{
    struct state *s = opaque;
    event("pool-free", s->tag, s->gets, 0);
}
static AVBufferPool *pool_for(struct state *s)
{
    return av_buffer_pool_init2(32, s, pool_alloc, pool_drop);
}
static void user_free(AVHWFramesContext *ctx)
{
    struct state *s = ctx->user_opaque;
    event("user-free", s->tag, ctx->device_ref != NULL, ctx->hwctx != NULL);
}
static void late_free(AVHWFramesContext *ctx)
{
    struct state *s = ctx->user_opaque;
    event("late-free", s->tag, av_buffer_get_ref_count(ctx->device_ref),
          ffhwframesctx(ctx)->pool_internal != NULL);
}
static void driver_uninit(AVHWFramesContext *ctx)
{
    struct state *s = ctx->user_opaque;
    event("driver-uninit", s->tag, ffhwframesctx(ctx)->pool_internal != NULL, ctx->pool != NULL);
    ctx->free = late_free;
}
static int driver_init(AVHWFramesContext *ctx)
{
    struct state *s = ctx->user_opaque;
    event("driver-init", s->tag, ctx->initial_pool_size, ctx->pool != NULL);
    if (s->internal) ffhwframesctx(ctx)->pool_internal = pool_for(s);
    if (s->limit) av_max_alloc(s->limit);
    return s->initial_result;
}
static int driver_get(AVHWFramesContext *ctx, AVFrame *frame)
{
    struct state *s = ctx->user_opaque;
    s->gets++;
    event("driver-get", s->tag, s->gets, frame->hw_frames_ctx != NULL);
    if (s->gets == s->fail_at) return AVERROR(EIO);
    frame->format = ctx->format;
    frame->width = ctx->width;
    frame->height = ctx->height;
    frame->buf[0] = av_buffer_pool_get(ctx->pool);
    if (!frame->buf[0]) return AVERROR(ENOMEM);
    frame->data[0] = frame->buf[0]->data;
    return s->get_result;
}
static int driver_map(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src, int flags)
{
    struct state *s = ctx->user_opaque;
    event("driver-map", s->tag, flags, src->buf[0] != NULL);
    if (s->map_result >= 0) {
        dst->buf[0] = av_buffer_ref(src->buf[0]);
        if (!dst->buf[0]) return AVERROR(ENOMEM);
        dst->data[0] = dst->buf[0]->data;
    }
    return s->map_result;
}
static const enum AVPixelFormat fmts[] = { AV_PIX_FMT_CUDA, AV_PIX_FMT_VAAPI, AV_PIX_FMT_NONE };
static const HWContextType driver = {
    .type = AV_HWDEVICE_TYPE_CUDA, .name = "frame-fixture", .pix_fmts = fmts,
    .device_hwctx_size = 1, .frames_hwctx_size = 512,
    .frames_init = driver_init, .frames_uninit = driver_uninit,
    .frames_get_buffer = driver_get, .map_from = driver_map,
};
static const HWContextType empty = {
    .type = AV_HWDEVICE_TYPE_OPENCL, .name = "no-frame-hooks", .pix_fmts = fmts,
    .device_hwctx_size = 1,
};
const HWContextType *const avhw_test_backends[] = { &driver, &empty, NULL };

static AVBufferRef *frames(AVBufferRef *device, struct state *s)
{
    AVBufferRef *ref = av_hwframe_ctx_alloc(device);
    if (!ref) abort();
    AVHWFramesContext *ctx = (AVHWFramesContext *)ref->data;
    if (strcmp(ctx->av_class->class_name, "AVHWFramesContext")) abort();
    event("created", ref->size == sizeof(*ctx), ctx->format == AV_PIX_FMT_NONE && ctx->sw_format == AV_PIX_FMT_NONE,
          ctx->device_ctx == (AVHWDeviceContext *)device->data && !av_buffer_is_writable(ref));
    ctx->user_opaque = s;
    ctx->free = user_free;
    ctx->format = AV_PIX_FMT_VAAPI;
    ctx->sw_format = AV_PIX_FMT_NV12;
    ctx->width = 17;
    ctx->height = 10;
    return ref;
}
static void get(AVBufferRef *ref, int limit)
{
    AVFrame *f = av_frame_alloc();
    int rc;
    if (!f) abort();
    f->format = AV_PIX_FMT_GRAY8;
    f->extended_data = NULL;
    if (limit) av_max_alloc(limit);
    rc = av_hwframe_get_buffer(ref, f, AV_HWFRAME_MAP_OVERWRITE);
    av_max_alloc(INT_MAX);
    event("result", rc, f->format, av_buffer_get_ref_count(ref));
    event("frame", f->hw_frames_ctx != NULL, f->buf[0] != NULL, f->extended_data == f->data);
    av_frame_free(&f);
}

static void pools(AVBufferRef *device)
{
    static const struct {
        int internal, external, initial, setup, fail_at, limit, width;
        enum AVPixelFormat format;
    } cases[] = {
        {1,0,3, 0,0,0,17, AV_PIX_FMT_CUDA},
        {1,1,3, 7,0,0,17, AV_PIX_FMT_VAAPI},
        {1,0,3, 0,2,0,17, AV_PIX_FMT_CUDA},
        {1,0,3,-7,0,0,17, AV_PIX_FMT_CUDA},
        {0,0,0, 0,0,0,17, AV_PIX_FMT_CUDA},
        {1,0,3, 0,0,1,17, AV_PIX_FMT_CUDA},
        {1,0,3, 0,0,64,17, AV_PIX_FMT_CUDA},
        {1,0,0, 0,0,0,-2, AV_PIX_FMT_CUDA},
        {1,0,0, 0,0,0,17, AV_PIX_FMT_GRAY8},
    };
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        struct state s = { .tag = i + 1, .internal = cases[i].internal, .limit = cases[i].limit,
                           .initial_result = cases[i].setup, .get_result = 11, .fail_at = cases[i].fail_at };
        struct state user = { .tag = 60 + i };
        AVBufferRef *ref = frames(device, &s);
        FFHWFramesContext *f = (FFHWFramesContext *)ref->data;
        AVBufferPool *external = cases[i].external ? pool_for(&user) : NULL;
        int rc;
        f->p.format = cases[i].format;
        f->p.width = cases[i].width;
        f->p.initial_pool_size = cases[i].initial;
        f->p.pool = external;
        rc = av_hwframe_ctx_init(ref);
        av_max_alloc(INT_MAX);
        event("init", rc, f->p.pool == external, f->p.pool == f->pool_internal);
        if (rc >= 0) {
            get(ref, 1);
            get(ref, 0);
            s.fail_at = s.gets + 1;
            get(ref, 0);
        }
        av_buffer_unref(&ref);
        av_buffer_pool_uninit(&external);
        event("device-count", av_buffer_get_ref_count(device), 0, 0);
    }
}
static void derived(AVBufferRef *device)
{
    struct state state[3] = {{ .tag = 31, .internal = 1 }, { .tag = 32 }, { .tag = 33 }};
    AVBufferRef *ref[3];
    for (int i = 0; i < 3; i++) {
        ref[i] = frames(device, &state[i]);
        FFHWFramesContext *f = (FFHWFramesContext *)ref[i]->data;
        if (i) {
            f->source_frames = av_buffer_ref(ref[i-1]);
            f->source_allocation_map_flags = i == 1 ? AV_HWFRAME_MAP_READ : AV_HWFRAME_MAP_WRITE;
            f->p.initial_pool_size = 9;
            f->p.width = 0;
        }
        event("derive", i, av_hwframe_ctx_init(ref[i]), 0);
    }
    get(ref[2], 0);
    get(ref[2], 1);
    get(ref[2], sizeof(AVBufferRef) + 8);
    state[0].fail_at = state[0].gets + 1;
    get(ref[2], 0);
    state[0].map_result = AVERROR(EIO);
    get(ref[2], 0);
    state[0].map_result = 9;
    state[1].map_result = 17;
    get(ref[2], 0);
    for (int i = 0; i < 3; i++) av_buffer_unref(&ref[i]);
}
int main(void)
{
    struct state spare = { .tag = 44 };
    AVBufferRef *device, *other, *ref;
    av_log_set_callback(logging);
    device = av_hwdevice_ctx_alloc(AV_HWDEVICE_TYPE_CUDA);
    other = av_hwdevice_ctx_alloc(AV_HWDEVICE_TYPE_OPENCL);
    if (!device || !other) return 1;
    for (int k = 0; k < 2; k++) {
        av_max_alloc(sizeof(FFHWFramesContext) + (k ? 1 : -1));
        ref = av_hwframe_ctx_alloc(device);
        av_max_alloc(INT_MAX);
        event("refusal", k, ref != NULL, av_buffer_get_ref_count(device));
        av_buffer_unref(&ref);
    }
    pools(device);
    derived(device);
    ref = frames(other, &spare);
    event("empty", av_hwframe_ctx_init(ref), ((AVHWFramesContext *)ref->data)->hwctx != NULL, 0);
    get(ref, 0);
    av_buffer_unref(&ref);
    av_buffer_unref(&other);
    av_buffer_unref(&device);
    return ferror(stdout);
}
