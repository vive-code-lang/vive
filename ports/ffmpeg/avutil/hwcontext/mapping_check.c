/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Runs against stock and checked hwcontext.c with the same three device callbacks. */
#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/error.h"
#include "libavutil/hwcontext_internal.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static int from_result, to_result, query_result, mutate, drop_count;
static AVBufferRef *redirect;
static enum AVPixelFormat first = AV_PIX_FMT_GRAY8;

static int query(AVHWFramesContext *ctx, enum AVHWFrameTransferDirection direction, enum AVPixelFormat **out)
{
    printf(" query:%d/%d", ctx->format, direction);
    if (query_result < 0) return query_result;
    *out = av_malloc_array(3, sizeof(**out));
    if (!*out) return AVERROR(ENOMEM);
    (*out)[0] = first; (*out)[1] = AV_PIX_FMT_NV12; (*out)[2] = AV_PIX_FMT_NONE;
    return query_result;
}
static int transfer(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src, int from)
{
    printf(" %s:%d/%d>%d/%dx%d", from ? "from" : "to", ctx->format, src->format,
           dst->format, dst->width, dst->height);
    if (dst->buf[0] && src->buf[0])
        dst->buf[0]->data[0] = (uint8_t)(src->buf[0]->data[0] + (from ? 1 : 2));
    return from ? from_result : to_result;
}
static int transfer_from(AVHWFramesContext *c, AVFrame *d, const AVFrame *s) { return transfer(c, d, s, 1); }
static int transfer_to(AVHWFramesContext *c, AVFrame *d, const AVFrame *s) { return transfer(c, d, s, 0); }

static int map(AVHWFramesContext *ctx, AVFrame *dst, const AVFrame *src, int flags, int from)
{
    printf(" %s:%d/%d>%d/%x", from ? "map-from" : "map-to", ctx->format, src->format, dst->format, flags);
    if (mutate) {
        dst->width = 77;
        if (!dst->buf[0]) dst->buf[0] = av_buffer_allocz(3);
    }
    if (from && redirect) {
        assert(!dst->hw_frames_ctx);
        dst->hw_frames_ctx = av_buffer_ref(redirect);
        assert(dst->hw_frames_ctx);
        dst->format = ((AVHWFramesContext *)redirect->data)->format;
    }
    return from ? from_result : to_result;
}
static int map_from(AVHWFramesContext *c, AVFrame *d, const AVFrame *s, int f) { return map(c, d, s, f, 1); }
static int map_to(AVHWFramesContext *c, AVFrame *d, const AVFrame *s, int f) { return map(c, d, s, f, 0); }
static int derive(AVHWFramesContext *dst, AVHWFramesContext *src, int flags, int from)
{
    FFHWFramesContext *sub = ffhwframesctx(dst);
    printf(" derive-%s:%d>%d/%d/%dx%d/%x/%x/%d", from ? "from" : "to",
           src->format, dst->format, dst->sw_format, dst->width, dst->height,
           flags, sub->source_allocation_map_flags, sub->source_frames->data == (uint8_t *)src);
    return from ? from_result : to_result;
}
static int derive_from(AVHWFramesContext *d, AVHWFramesContext *s, int f) { return derive(d, s, f, 1); }
static int derive_to(AVHWFramesContext *d, AVHWFramesContext *s, int f) { return derive(d, s, f, 0); }
static void frames_drop(AVHWFramesContext *ctx)
{
    printf(" frames-drop:%d/%d", ctx->format, !!ffhwframesctx(ctx)->source_frames);
}

static const enum AVPixelFormat formats[] = { AV_PIX_FMT_VAAPI, AV_PIX_FMT_CUDA, AV_PIX_FMT_VDPAU, AV_PIX_FMT_NONE };
#define HW_TEST_BACKEND(id, name_) \
    .type = id, .name = name_, .pix_fmts = formats, .frames_uninit = frames_drop, \
    .transfer_get_formats = query, .transfer_data_from = transfer_from, .transfer_data_to = transfer_to, \
    .map_from = map_from, .map_to = map_to, .frames_derive_from = derive_from, .frames_derive_to = derive_to
static const HWContextType a = { HW_TEST_BACKEND(AV_HWDEVICE_TYPE_VAAPI, "fixture-vaapi") };
static const HWContextType b = { HW_TEST_BACKEND(AV_HWDEVICE_TYPE_CUDA, "fixture-cuda") };
static const HWContextType plain = {
    .type = AV_HWDEVICE_TYPE_VDPAU, .name = "fixture-plain", .pix_fmts = formats,
    .frames_uninit = frames_drop,
};
const HWContextType *const avhw_test_backends[] = { &a, &b, &plain, NULL };

static AVBufferRef *frames(AVBufferRef *device, enum AVPixelFormat fmt)
{
    AVBufferRef *r = av_hwframe_ctx_alloc(device);
    AVHWFramesContext *ctx;
    assert(r);
    ctx = (AVHWFramesContext *)r->data;
    ctx->format = fmt; ctx->sw_format = AV_PIX_FMT_GRAY8; ctx->width = 11; ctx->height = 9;
    assert(av_hwframe_ctx_init(r) == 0);
    return r;
}
static AVFrame *frame(AVBufferRef *ctx, int fmt, int buffered)
{
    AVFrame *f = av_frame_alloc();
    assert(f);
    if (ctx) { f->hw_frames_ctx = av_buffer_ref(ctx); assert(f->hw_frames_ctx); }
    if (buffered) {
        f->buf[0] = av_buffer_alloc(64); assert(f->buf[0]);
        memset(f->buf[0]->data, 17, 64);
        f->data[0] = f->buf[0]->data; f->linesize[0] = 8;
        f->width = 7; f->height = 5;
    }
    f->format = fmt; f->pts = 46;
    return f;
}
static void report_frame(int status, const AVFrame *f)
{
    printf(" =%d fmt=%d size=%dx%d buf=%d first=%d owner=%d\n", status, f->format, f->width, f->height,
           !!f->buf[0], f->buf[0] ? f->buf[0]->data[0] : 0, !!f->hw_frames_ctx);
}
static void log_line(void *ptr, int level, const char *fmt, va_list args)
{
    printf(" log:%d:", level);
    vprintf(fmt, args);
}

static void transfers(AVBufferRef *fa, AVBufferRef *fb, AVBufferRef *fc)
{
    const int outcomes[] = { 0, 4, AVERROR(ENOSYS), AVERROR(EINVAL) };
    AVFrame *hw = frame(fa, AV_PIX_FMT_VAAPI, 1), *other = frame(fb, AV_PIX_FMT_CUDA, 1);
    AVFrame *sw = frame(NULL, AV_PIX_FMT_GRAY8, 1);
    enum AVPixelFormat *list = NULL;
    for (int d = 0; d < 2; d++) {
        printf("formats");
        query_result = 3;
        int ret = av_hwframe_transfer_get_formats(fa, d, &list, 77);
        assert(ret == 3 && list);
        printf(" =%d %d/%d/%d\n", ret, list[0], list[1], list[2]);
        av_freep(&list);
    }
    query_result = AVERROR(EAGAIN);
    printf("noformats");
    int ret = av_hwframe_transfer_get_formats(fa, AV_HWFRAME_TRANSFER_DIRECTION_FROM, &list, 0);
    printf(" =%d/%d", ret, !list);
    ret = av_hwframe_transfer_get_formats(fc, AV_HWFRAME_TRANSFER_DIRECTION_TO, &list, 0);
    printf(" missing=%d/%d\n", ret, !list);
    for (unsigned i = 0; i < sizeof(outcomes)/sizeof(*outcomes); i++) {
        from_result = outcomes[i];
        for (unsigned j = 0; j < sizeof(outcomes)/sizeof(*outcomes); j++) {
            to_result = outcomes[j];
            printf("hw-hw %d %d", from_result, to_result);
            ret = av_hwframe_transfer_data(other, hw, 0x91);
            report_frame(ret, other);
        }
        to_result = from_result;
        printf("hw-sw"); ret = av_hwframe_transfer_data(sw, hw, 4); report_frame(ret, sw);
        printf("sw-hw"); ret = av_hwframe_transfer_data(other, sw, 4); report_frame(ret, other);
    }
    printf("sw-sw"); ret = av_hwframe_transfer_data(sw, sw, 0); report_frame(ret, sw);
    for (int shape = 0; shape < 7; shape++) {
        int fmt = shape == 1 || shape == 5 ? AV_PIX_FMT_NV12 : AV_PIX_FMT_NONE;
        AVFrame *dst = frame(NULL, fmt, 0);
        from_result = shape == 4 ? AVERROR(EIO) : 0;
        query_result = shape == 2 || shape == 5 ? AVERROR(EPERM) : 0;
        first = shape == 3 ? AV_PIX_FMT_NONE : AV_PIX_FMT_GRAY8;
        printf("allocate %d", shape);
        if (shape == 6) av_max_alloc(1);
        ret = av_hwframe_transfer_data(dst, hw, 31);
        if (shape == 6) av_max_alloc(SIZE_MAX);
        report_frame(ret, dst);
        av_frame_free(&dst);
    }
    AVFrame *empty = frame(NULL, AV_PIX_FMT_NONE, 0);
    printf("allocate-nonhardware"); ret = av_hwframe_transfer_data(empty, sw, 0); report_frame(ret, empty);
    av_frame_free(&empty); av_frame_free(&sw); av_frame_free(&other); av_frame_free(&hw);
}

static void mappings(AVBufferRef *fa, AVBufferRef *fb, AVBufferRef *fc)
{
    const int outcomes[] = { 0, 2, AVERROR(ENOSYS), AVERROR(EIO) };
    AVFrame *s = frame(fa, AV_PIX_FMT_VAAPI, 1);
    for (unsigned i = 0; i < 4; i++) for (unsigned j = 0; j < 4; j++) {
        AVFrame *d = frame(fb, AV_PIX_FMT_CUDA, 0);
        AVBufferRef *before = d->hw_frames_ctx;
        from_result = outcomes[i]; to_result = outcomes[j]; mutate = 1;
        printf("map %d %d", from_result, to_result);
        int ret = av_hwframe_map(d, s, AV_HWFRAME_MAP_READ | AV_HWFRAME_MAP_DIRECT);
        assert(d->hw_frames_ctx == before);
        report_frame(ret,d);
        av_frame_free(&d);
    }
    mutate = 0; from_result = AVERROR(ENOSYS); to_result = 11;
    for (int i = 0; i < 5; i++) {
        AVBufferRef *owner = i == 0 ? NULL : i == 1 ? fc : fb;
        AVFrame *d = frame(owner, i == 1 ? AV_PIX_FMT_VDPAU : i == 2 ? AV_PIX_FMT_GRAY8 : AV_PIX_FMT_CUDA, 0);
        s->format = i == 3 ? AV_PIX_FMT_GRAY8 : AV_PIX_FMT_VAAPI;
        redirect = i == 0 ? fb : NULL;
        printf("availability %d", i);
        int ret = av_hwframe_map(d, s, 0xf0);
        report_frame(ret,d);
        av_frame_free(&d);
    }
    redirect = NULL; av_frame_free(&s);
}

static void on_unmap(AVHWFramesContext *ctx, HWMapDescriptor *desc)
{
    int *tag = desc->priv;
    printf(" final-map:%d/%d/%d/%lld/%d", *tag, ctx->format, desc->source->format,
           (long long)desc->source->pts, desc->hw_frames_ctx->data == (uint8_t *)ctx);
    drop_count++;
}
static void descriptors(AVBufferRef *fa)
{
    int tag = 31;
    AVFrame *s = frame(fa, AV_PIX_FMT_VAAPI, 1), *d = frame(fa, AV_PIX_FMT_GRAY8, 0);
    AVFrame *back = frame(fa, AV_PIX_FMT_VAAPI, 0), *replacement = frame(fa, AV_PIX_FMT_VAAPI, 1);
    replacement->pts = 271;
    printf("bad-unmap");
    int ret = av_hwframe_map(back, d, 0);
    assert(ret == AVERROR(EINVAL)); report_frame(ret, back);
    ret = ff_hwframe_map_create(fa, d, s, on_unmap, &tag);
    assert(ret == 0);
    AVBufferRef *hold = av_buffer_ref(d->buf[0]);
    assert(hold);
    ret = av_hwframe_map(back, d, 0);
    assert(!ret && back->buf[0]->data == s->buf[0]->data);
    printf("reverse=%lld ", (long long)back->pts);
    ret = ff_hwframe_map_replace(d, replacement);
    assert(!ret);
    ret = av_hwframe_map(back, d, 0);
    assert(!ret && back->buf[0]->data == replacement->buf[0]->data);
    printf("replace=%lld", (long long)back->pts);
    av_frame_free(&replacement); av_frame_free(&s); av_frame_free(&back); av_frame_free(&d);
    printf(" holders=%d", drop_count); av_buffer_unref(&hold);
    printf(" dropped=%d\n",drop_count);
    assert(drop_count == 1);
    for (int i = 0; i < 4; i++) {
        s = frame(fa, AV_PIX_FMT_VAAPI, i != 2);
        d = frame(NULL, AV_PIX_FMT_GRAY8, 0);
        int refs = av_buffer_get_ref_count(fa);
        if (i == 0 || i == 1) av_max_alloc(i ? sizeof(HWMapDescriptor) + 1 : 1);
        ret = ff_hwframe_map_create(fa,d,s,NULL,NULL);
        if (i == 0 || i == 1) av_max_alloc(SIZE_MAX);
        printf("create %d =%d held=%d buf=%d", i,ret,av_buffer_get_ref_count(fa)-refs,!!d->buf[0]);
        av_frame_free(&s); av_frame_free(&d); printf(" refs=%d\n",av_buffer_get_ref_count(fa));
    }
}

static void derivations(AVBufferRef *da, AVBufferRef *db, AVBufferRef *dc, AVBufferRef *fa, AVBufferRef *fb)
{
    const int outcomes[] = { 0, AVERROR(ENOSYS), AVERROR(EIO), 3 };
    for (unsigned i = 0; i < 4; i++) for (unsigned j = 0; j < 4; j++) {
        AVBufferRef *out = fa;
        from_result = outcomes[i]; to_result = outcomes[j];
        printf("derive %d %d",from_result,to_result);
        int ret = av_hwframe_ctx_create_derived(&out, AV_PIX_FMT_CUDA, db, fa, 0x113);
        assert(!ret || out == fa);
        printf(" result=%d changed=%d",ret,out!=fa);
        if (!ret) {
            assert(ffhwframesctx((AVHWFramesContext *)out->data)->source_allocation_map_flags ==
                   (AV_HWFRAME_MAP_READ | AV_HWFRAME_MAP_WRITE));
            av_buffer_unref(&out);
        }
        printf(" refs=%d\n",av_buffer_get_ref_count(fa));
    }
    from_result = AVERROR(ENOSYS); to_result = AVERROR(ENOSYS);
    AVBufferRef *derived = NULL, *undone = NULL;
    printf("derive-plain");
    assert(av_hwframe_ctx_create_derived(&derived, AV_PIX_FMT_VDPAU, dc, fa, 7) == 0);
    assert(av_hwframe_ctx_create_derived(&undone, AV_PIX_FMT_VAAPI, da, derived, 0) == 0);
    assert(undone->data == fa->data);
    av_buffer_unref(&undone);
    av_max_alloc(1);
    undone = fa;
    int ret = av_hwframe_ctx_create_derived(&undone, AV_PIX_FMT_VAAPI, da, derived, 0);
    av_max_alloc(SIZE_MAX);
    printf(" unmap-oom=%d/%d",ret,!undone);
    assert(ret == AVERROR(ENOMEM) && !undone);
    av_max_alloc(1);
    undone = fa;
    ret = av_hwframe_ctx_create_derived(&undone, AV_PIX_FMT_CUDA, db, fa, 0);
    av_max_alloc(SIZE_MAX);
    printf(" derive-oom=%d/%d\n",ret,undone==fa);
    assert(ret == AVERROR(ENOMEM) && undone==fa);
    AVFrame *s = frame(fa, AV_PIX_FMT_VAAPI, 1), *mapped = frame(derived, AV_PIX_FMT_VDPAU, 0);
    AVFrame *back = frame(fa, AV_PIX_FMT_VAAPI, 0), *another = frame(fb, AV_PIX_FMT_CUDA, 1);
    assert(!ff_hwframe_map_create(fa, mapped, s, NULL, NULL));
    ret = av_hwframe_map(back,mapped,0);
    assert(!ret && back->buf[0]->data == s->buf[0]->data);
    printf("derived-reverse=%d ",ret);
    ret = av_hwframe_transfer_data(another,mapped,0); printf("derived-from=%d ",ret);
    ret = av_hwframe_transfer_data(mapped,another,0); printf("derived-to=%d\n",ret);
    av_frame_free(&s); av_frame_free(&mapped); av_frame_free(&back); av_frame_free(&another); av_buffer_unref(&derived);
}

int main(void)
{
    av_log_set_callback(log_line);
    AVBufferRef *da = av_hwdevice_ctx_alloc(a.type), *db = av_hwdevice_ctx_alloc(b.type);
    AVBufferRef *dc = av_hwdevice_ctx_alloc(plain.type);
    assert(da && db && dc);
    AVBufferRef *fa = frames(da,AV_PIX_FMT_VAAPI), *fb = frames(db,AV_PIX_FMT_CUDA), *fc = frames(dc,AV_PIX_FMT_VDPAU);
    transfers(fa,fb,fc); mappings(fa,fb,fc); descriptors(fa); derivations(da,db,dc,fa,fb);
    printf("end-refs=%d/%d/%d",av_buffer_get_ref_count(fa),av_buffer_get_ref_count(fb),av_buffer_get_ref_count(fc));
    av_buffer_unref(&fa); av_buffer_unref(&fb); av_buffer_unref(&fc);
    printf(" devices=%d/%d/%d\n",av_buffer_get_ref_count(da),av_buffer_get_ref_count(db),av_buffer_get_ref_count(dc));
    av_buffer_unref(&da); av_buffer_unref(&db); av_buffer_unref(&dc);
    return 0;
}
