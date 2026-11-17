/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <string.h>
#include <CoreGraphics/CoreGraphics.h>
#include "libavutil/hwcontext.h"
#include "libavutil/hwcontext_videotoolbox.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

static void string(CFStringRef value)
{
    char s[256];
    if (value && CFStringGetCString(value, s, sizeof(s), kCFStringEncodingUTF8)) printf(" %s", s);
    else printf(" -");
}

static void observe_attachments(CVPixelBufferRef pixel, AVFrame *f)
{
    const CFStringRef names[] = {kCVImageBufferYCbCrMatrixKey, kCVImageBufferColorPrimariesKey,
        kCVImageBufferTransferFunctionKey, kCVImageBufferChromaLocationTopFieldKey};
    for (unsigned i = 0; i < 256; ++i) {
        /* Reuse the same buffer to observe stale-key removal as metadata changes. */
        f->sample_aspect_ratio = (AVRational){(int)((i * 7) % 23) - 11, (int)((i * 11) % 19)};
        f->colorspace = i % 20;
        f->color_primaries = (i * 5) % 24;
        f->color_trc = (i * 11) % 23;
        f->chroma_location = (i * 13) % 8;
        printf("attach %u %d", i, av_vt_pixbuf_set_attachments(NULL, pixel, f));
        for (unsigned k = 0; k < sizeof(names) / sizeof(*names); ++k) {
            CFStringRef s = CVBufferCopyAttachment(pixel, names[k], NULL);
            string(s);
            if (s) CFRelease(s);
        }
        CFDictionaryRef ratio = CVBufferCopyAttachment(pixel, kCVImageBufferPixelAspectRatioKey, NULL);
        if (ratio) {
            int n, d;
            CFNumberGetValue(CFDictionaryGetValue(ratio, kCVImageBufferPixelAspectRatioHorizontalSpacingKey),
                             kCFNumberIntType, &n);
            CFNumberGetValue(CFDictionaryGetValue(ratio, kCVImageBufferPixelAspectRatioVerticalSpacingKey),
                             kCFNumberIntType, &d);
            printf(" %d/%d", n, d);
            CFRelease(ratio);
        } else printf(" -");
        CFNumberRef gamma = CVBufferCopyAttachment(pixel, kCVImageBufferGammaLevelKey, NULL);
        if (gamma) {
            float value;
            CFNumberGetValue(gamma, kCFNumberFloat32Type, &value);
            printf(" %a", (double)value);
            CFRelease(gamma);
        } else printf(" -");
        CGColorSpaceRef space = (CGColorSpaceRef)CVBufferCopyAttachment(pixel, kCVImageBufferCGColorSpaceKey, NULL);
        if (space) {
            CFStringRef name = CGColorSpaceCopyName(space);
            string(name);
            if (name) CFRelease(name);
            printf("/%d/%zu", (int)CGColorSpaceGetModel(space), CGColorSpaceGetNumberOfComponents(space));
            CGColorSpaceRelease(space);
        } else printf(" -");
        putchar('\n');
    }
}

static int packed(AVFrame *f, uint8_t **out)
{
    int n = av_image_get_buffer_size(f->format, f->width, f->height, 1);
    if (n < 0) return n;
    *out = av_malloc(n);
    if (!*out) return AVERROR(ENOMEM);
    return av_image_copy_to_buffer(*out, n, (const uint8_t *const *)f->data, f->linesize,
                                   f->format, f->width, f->height, 1);
}

static int frames(AVBufferRef *dev, enum AVPixelFormat fmt, enum AVColorRange range, int *observed)
{
    AVBufferRef *ref = av_hwframe_ctx_alloc(dev);
    AVHWFramesContext *ctx = (AVHWFramesContext *)ref->data;
    AVFrame *src = av_frame_alloc(), *gpu = av_frame_alloc(), *dst = av_frame_alloc(), *map = av_frame_alloc();
    uint8_t *a = NULL, *b = NULL;
    int failed = 0;
    ctx->sw_format = fmt;
    ctx->format = AV_PIX_FMT_VIDEOTOOLBOX;
    ctx->width = 64;
    ctx->height = 34;
    ((AVVTFramesContext *)ctx->hwctx)->color_range = range;
    int rc = av_hwframe_ctx_init(ref);
    printf("frames %d %d init %d", fmt, range, rc);
    if (rc < 0) goto out;
    enum AVPixelFormat *formats = NULL;
    rc = av_hwframe_transfer_get_formats(ref, AV_HWFRAME_TRANSFER_DIRECTION_FROM, &formats, 0);
    printf(" formats %d", rc);
    if (formats) {
        for (int i = 0; formats[i] != AV_PIX_FMT_NONE; ++i) printf(" %d", formats[i]);
        av_free(formats);
    }
    rc = av_hwframe_get_buffer(ref, gpu, 0);
    printf(" pool %d", rc);
    if (rc < 0) goto out;
    CVPixelBufferRef pixel = (CVPixelBufferRef)gpu->data[3];
    printf(" cv %08x", CVPixelBufferGetPixelFormatType(pixel));
    src->format = fmt; src->width = ctx->width; src->height = ctx->height;
    if (av_frame_get_buffer(src,32) < 0) { failed = 1; goto out; }
    for (int k = 0; k < AV_NUM_DATA_POINTERS && src->buf[k]; ++k)
        for (size_t j = 0; j < src->buf[k]->size; ++j)
            src->buf[k]->data[j] = (uint8_t)(j * 197 + (j >> 5) + k * 23);
    rc = av_hwframe_transfer_data(gpu, src, 0);
    printf(" upload %d", rc);
    if (rc < 0) goto out;
    rc = av_hwframe_transfer_data(dst, gpu, 0);
    printf(" download %d", rc);
    if (rc < 0) goto out;
    int n = packed(src, &a), written = packed(dst, &b);
    if (n < 0 || n != written || memcmp(a, b, n)) { failed = 1; goto out; }
    fwrite(b, 1, written, stdout);
    gpu->pts = 1949;
    rc = av_hwframe_map(map, gpu, AV_HWFRAME_MAP_READ);
    printf(" map %d %d %d %d %"PRId64, rc, map->format, map->width, map->height, map->pts);
    av_frame_unref(map);
    map->format = AV_PIX_FMT_MONOWHITE;
    printf(" wrong %d", av_hwframe_map(map,gpu,AV_HWFRAME_MAP_READ));
    src->width = ctx->width + 3;
    printf(" oversize %d", av_hwframe_transfer_data(gpu, src, 0));
    if (!*observed) { ++*observed; observe_attachments(pixel, gpu); }
out:
    putchar('\n');
    av_free(a); av_free(b);
    av_frame_free(&map); av_frame_free(&dst); av_frame_free(&gpu); av_frame_free(&src);
    av_buffer_unref(&ref);
    return failed;
}

int main(void)
{
    AVBufferRef *dev = NULL;
    av_log_set_level(AV_LOG_QUIET);
    if (av_hwdevice_ctx_create(&dev, AV_HWDEVICE_TYPE_VIDEOTOOLBOX, NULL, NULL, 0) < 0) return 1;
    AVHWFramesConstraints *c = av_hwdevice_get_hwframe_constraints(dev, NULL);
    if (!c) return 1;
    for (int i = -1; i < 300; ++i) {
        printf("color %d", i);
        string(av_map_videotoolbox_color_matrix_from_av(i));
        string(av_map_videotoolbox_color_primaries_from_av(i));
        string(av_map_videotoolbox_color_trc_from_av(i));
        string(av_map_videotoolbox_chroma_loc_from_av(i));
        putchar('\n');
    }
    for (int f = -1; f < AV_PIX_FMT_NB; ++f) {
        uint32_t a = av_map_videotoolbox_format_from_pixfmt2(f,0);
        uint32_t b = av_map_videotoolbox_format_from_pixfmt2(f,1);
        printf("format %d %x %x %d %d\n", f,a,b,av_map_videotoolbox_format_to_pixfmt(a),av_map_videotoolbox_format_to_pixfmt(b));
    }
    int failed = 0, observed = 0;
    for (int k = 0; c->valid_sw_formats[k] != AV_PIX_FMT_NONE; ++k)
        for (int range = AVCOL_RANGE_UNSPECIFIED; range < AVCOL_RANGE_NB; ++range)
            failed |= frames(dev, c->valid_sw_formats[k], range, &observed);
    av_hwframe_constraints_free(&c);
    av_buffer_unref(&dev);
    return failed || !observed || ferror(stdout);
}
