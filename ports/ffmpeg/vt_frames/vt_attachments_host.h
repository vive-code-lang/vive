/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vt_color_names.h"

static CFStringRef vt_attachment_key(unsigned key)
{
    const CFStringRef keys[] = { kCVImageBufferYCbCrMatrixKey, kCVImageBufferColorPrimariesKey,
        kCVImageBufferTransferFunctionKey, kCVImageBufferChromaLocationTopFieldKey,
        kCVImageBufferPixelAspectRatioKey, kCVImageBufferGammaLevelKey, kCVImageBufferCGColorSpaceKey };
    return keys[key];
}

bool ff_vive_vtf_attach_set(uint64_t pixel, uint64_t key, uint64_t value)
{
    CVBufferSetAttachment((CVPixelBufferRef)(uintptr_t)pixel, vt_attachment_key(key),
                          (CFTypeRef)(uintptr_t)value, kCVAttachmentMode_ShouldPropagate);
    return true;
}

bool ff_vive_vtf_attach_remove(uint64_t pixel, uint64_t key)
{
    CVBufferRemoveAttachment((CVPixelBufferRef)(uintptr_t)pixel, vt_attachment_key(key));
    return true;
}

bool ff_vive_vtf_color_warning(uint64_t log_ctx, uint64_t kind, uint64_t code)
{
    void *log = VTF_AS(void, log_ctx);
    if (!kind) av_log(log, AV_LOG_WARNING, "Color space %s is not supported.\n", av_color_space_name(code));
    else if (kind == 1) av_log(log, AV_LOG_WARNING, "Color primaries %s is not supported.\n", av_color_primaries_name(code));
    else av_log(log, AV_LOG_WARNING, "Color transfer function %s is not supported.\n", av_color_transfer_name(code));
    return true;
}

bool ff_vive_vtf_metadata(uint64_t frame, uint64_t *num, uint64_t *den, uint64_t *matrix, uint64_t *primaries, uint64_t *trc, uint64_t *loc)
{
    AVFrame *f = VTF_AS(AVFrame, frame);
    *num = f->sample_aspect_ratio.num;
    *den = f->sample_aspect_ratio.den;
    *matrix = f->colorspace;
    *primaries = f->color_primaries;
    *trc = f->color_trc;
    *loc = f->chroma_location;
    return true;
}

bool ff_vive_vtf_ratio(uint64_t num, uint64_t den, uint64_t *numerator, uint64_t *denominator)
{
    int n, d;
    av_reduce(&n, &d, (int)num, (int)den, UINT32_MAX);
    *numerator = n;
    *denominator = d;
    return true;
}

bool ff_vive_vtf_cf_integer(uint64_t value, uint64_t *item)
{
    int n = value;
    *item = (uintptr_t)CFNumberCreate(kCFAllocatorDefault, kCFNumberIntType, &n);
    return true;
}

bool ff_vive_vtf_cf_float(uint64_t bits, uint64_t *item)
{
    uint32_t word = bits;
    Float32 value;
    memcpy(&value, &word, sizeof(value));
    *item = (uintptr_t)CFNumberCreate(NULL, kCFNumberFloat32Type, &value);
    return true;
}

bool ff_vive_vtf_aspect_dict(uint64_t *dict)
{
    *dict = (uintptr_t)CFDictionaryCreateMutable(kCFAllocatorDefault, 2, &kCFCopyStringDictionaryKeyCallBacks,
                                             &kCFTypeDictionaryValueCallBacks);
    return true;
}

bool ff_vive_vtf_aspect_entry(uint64_t dict, uint64_t axis, uint64_t value)
{
    CFDictionarySetValue((CFMutableDictionaryRef)(uintptr_t)dict, axis ?
                         kCVImageBufferPixelAspectRatioVerticalSpacingKey :
                         kCVImageBufferPixelAspectRatioHorizontalSpacingKey, (CFTypeRef)(uintptr_t)value);
    return true;
}

bool ff_vive_vtf_attachment_release(uint64_t value)
{
    CFRelease((CFTypeRef)(uintptr_t)value);
    return true;
}

bool ff_vive_vtf_copied_attachments(uint64_t pixel, uint64_t *dict)
{
    *dict = 0;
#if (TARGET_OS_OSX && __MAC_OS_X_VERSION_MAX_ALLOWED >= 100800) || (TARGET_OS_IOS && __IPHONE_OS_VERSION_MAX_ALLOWED >= 100000)
    if (__builtin_available(macOS 10.8, iOS 10, *))
        *dict = (uintptr_t)vt_cv_buffer_copy_attachments((CVBufferRef)(uintptr_t)pixel, kCVAttachmentMode_ShouldPropagate);
#endif
    return true;
}

bool ff_vive_vtf_cg_space(uint64_t dict, uint64_t *colorspace)
{
    *colorspace = 0;
#if (TARGET_OS_OSX && __MAC_OS_X_VERSION_MAX_ALLOWED >= 100800) || (TARGET_OS_IOS && __IPHONE_OS_VERSION_MAX_ALLOWED >= 100000)
    if (__builtin_available(macOS 10.8, iOS 10, *))
        *colorspace = (uintptr_t)CVImageBufferCreateColorSpaceFromAttachments((CFDictionaryRef)(uintptr_t)dict);
#endif
    return true;
}

static int vt_pixbuf_set_attachments(void *log, CVPixelBufferRef pixel, const AVFrame *frame)
{
    uint64_t rc;
    return vive_vt_set_attachments((uintptr_t)log, (uintptr_t)pixel, (uintptr_t)frame,
                                   AVERROR(ENOMEM), &rc) ? (int)rc : AVERROR_BUG;
}
