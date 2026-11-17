/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vt_session_api.h"
#define VTS(type, raw) ((type *)(uintptr_t)(raw))

static void videotoolbox_decoder_callback(void *opaque, void *source, OSStatus os, VTDecodeInfoFlags flags,
                                          CVImageBufferRef image, CMTime pts, CMTime duration)
{
    vive_vt_session_picture((uintptr_t)opaque, (uintptr_t)image, os);
}

static CFStringRef vt_session_key(unsigned key)
{
    const CFStringRef keys[] = {kCVPixelBufferPixelFormatTypeKey, kCVPixelBufferIOSurfacePropertiesKey,
        kCVPixelBufferWidthKey, kCVPixelBufferHeightKey,
#if TARGET_OS_IPHONE
        kCVPixelBufferOpenGLESCompatibilityKey,
#else
        kCVPixelBufferIOSurfaceOpenGLTextureCompatibilityKey,
#endif
        kVTVideoDecoderSpecification_EnableHardwareAcceleratedVideoDecoder,
        kVTVideoDecoderSpecification_RequireHardwareAcceleratedVideoDecoder,
        kCMFormatDescriptionExtension_SampleDescriptionExtensionAtoms,
        CFSTR("esds"), CFSTR("avcC"), CFSTR("hvcC"), CFSTR("vpcC"), CFSTR("av1C")};
    return keys[key];
}

bool ff_vive_vts_dictionary(uint64_t capacity, uint64_t *dict)
{
    *dict = (uintptr_t)CFDictionaryCreateMutable(kCFAllocatorDefault, capacity, &kCFTypeDictionaryKeyCallBacks,
                                                 &kCFTypeDictionaryValueCallBacks);
    return true;
}

bool ff_vive_vts_integer(uint64_t value, uint64_t *ref)
{
    int32_t n = value;
    *ref = (uintptr_t)CFNumberCreate(kCFAllocatorDefault, kCFNumberSInt32Type, &n);
    return true;
}

bool ff_vive_vts_set(uint64_t dict, uint64_t key, uint64_t value)
{
    CFDictionarySetValue((CFMutableDictionaryRef)(uintptr_t)dict, vt_session_key(key), (CFTypeRef)(uintptr_t)value);
    return true;
}

bool ff_vive_vts_true(uint64_t dict, uint64_t key)
{
    CFDictionarySetValue((CFMutableDictionaryRef)(uintptr_t)dict, vt_session_key(key), kCFBooleanTrue);
    return true;
}

bool ff_vive_vts_release(uint64_t value)
{
    CFRelease((CFTypeRef)(uintptr_t)value);
    return true;
}

bool ff_vive_vts_record(uint64_t codec, uint64_t atom, uint64_t *data)
{
    AVCodecContext *c = VTS(AVCodecContext, codec);
    switch (atom) {
    case 8: *data = (uintptr_t)videotoolbox_esds_extradata_create(c); break;
    case 9: *data = (uintptr_t)ff_videotoolbox_avcc_extradata_create(c); break;
    case 10: *data = (uintptr_t)ff_videotoolbox_hvcc_extradata_create(c); break;
#if CONFIG_VP9_VIDEOTOOLBOX_HWACCEL
    case 11: *data = (uintptr_t)ff_videotoolbox_vpcc_extradata_create(c); break;
#endif
#if CONFIG_AV1_VIDEOTOOLBOX_HWACCEL
    case 12: *data = (uintptr_t)ff_videotoolbox_av1c_extradata_create(c); break;
#endif
    default: *data = 0; break;
    }
    return true;
}

bool ff_vive_vts_session(uint64_t codec, uint64_t *session)
{
    *session = (uintptr_t)videotoolbox_get_context(VTS(AVCodecContext, codec));
    return true;
}

bool ff_vive_vts_state(uint64_t codec, uint64_t *internal)
{
    *internal = (uintptr_t)VTS(AVCodecContext, codec)->internal->hwaccel_priv_data;
    return true;
}

bool ff_vive_vts_resources(uint64_t session, uint64_t *desc, uint64_t *instance)
{
    AVVideotoolboxContext *s = VTS(AVVideotoolboxContext, session);
    *desc = (uintptr_t)s->cm_fmt_desc;
    *instance = (uintptr_t)s->session;
    return true;
}

bool ff_vive_vts_clear_desc(uint64_t session)
{
    VTS(AVVideotoolboxContext, session)->cm_fmt_desc = NULL;
    return true;
}

bool ff_vive_vts_clear_instance(uint64_t session)
{
    VTS(AVVideotoolboxContext, session)->session = NULL;
    return true;
}

bool ff_vive_vts_invalidate(uint64_t instance)
{
    VTDecompressionSessionInvalidate((VTDecompressionSessionRef)(uintptr_t)instance);
    return true;
}

bool ff_vive_vts_info(uint64_t codec, uint64_t session, uint64_t *kind, uint64_t *raw, uint64_t *previous, uint64_t *width, uint64_t *height, uint64_t *pixel, uint64_t *extra, uint64_t *vp9, uint64_t *av1)
{
    AVCodecContext *c = VTS(AVCodecContext, codec);
    AVVideotoolboxContext *s = VTS(AVVideotoolboxContext, session);
    switch (c->codec_id) {
    case AV_CODEC_ID_H263:       *kind = 1; break;
    case AV_CODEC_ID_H264:       *kind = 2; break;
    case AV_CODEC_ID_HEVC:       *kind = 3; break;
    case AV_CODEC_ID_MPEG1VIDEO: *kind = 4; break;
    case AV_CODEC_ID_MPEG2VIDEO: *kind = 5; break;
    case AV_CODEC_ID_MPEG4:      *kind = 6; break;
    case AV_CODEC_ID_PRORES:     *kind = 7; break;
    case AV_CODEC_ID_VP9:        *kind = 8; break;
    case AV_CODEC_ID_AV1:        *kind = 9; break;
    default:                    *kind = 0; break;
    }
    *raw = c->codec_tag;
    *previous = (uint32_t)s->cm_codec_type;
    *width = c->width;
    *height = c->height;
    *pixel = s->cv_pix_fmt_type;
    *extra = c->extradata_size;
    *vp9 = CONFIG_VP9_VIDEOTOOLBOX_HWACCEL;
    *av1 = CONFIG_AV1_VIDEOTOOLBOX_HWACCEL;
    return true;
}

bool ff_vive_vts_set_codec(uint64_t session, uint64_t tag)
{
    VTS(AVVideotoolboxContext, session)->cm_codec_type = tag;
    return true;
}

bool ff_vive_vts_register_pro(uint64_t codec)
{
#if defined(MAC_OS_X_VERSION_10_9) && !TARGET_OS_IPHONE && (MAC_OS_X_VERSION_MAX_ALLOWED >= MAC_OS_X_VERSION_10_9) && AV_HAS_BUILTIN(__builtin_available)
    if (__builtin_available(macOS 10.9, *)) VTRegisterProfessionalVideoWorkflowVideoDecoders();
#endif
    return true;
}

bool ff_vive_vts_register(uint64_t tag)
{
#if defined(MAC_OS_VERSION_11_0) && !TARGET_OS_IPHONE && (MAC_OS_X_VERSION_MAX_ALLOWED >= MAC_OS_VERSION_11_0) && AV_HAS_BUILTIN(__builtin_available)
    if (__builtin_available(macOS 11.0, *)) VTRegisterSupplementalVideoDecoderIfAvailable(tag);
#endif
    return true;
}

bool ff_vive_vts_description(uint64_t session, uint64_t tag, uint64_t width, uint64_t height, uint64_t spec, uint64_t *desc)
{
    CMFormatDescriptionRef description = NULL;
    OSStatus rc = CMVideoFormatDescriptionCreate(kCFAllocatorDefault, tag, width, height,
        (CFDictionaryRef)(uintptr_t)spec, &description);
    VTS(AVVideotoolboxContext, session)->cm_fmt_desc = rc ? NULL : description;
    *desc = (uintptr_t)VTS(AVVideotoolboxContext, session)->cm_fmt_desc;
    return true;
}

bool ff_vive_vts_create(uint64_t session, uint64_t internal, uint64_t spec, uint64_t attrs, uint64_t *os)
{
    AVVideotoolboxContext *s = VTS(AVVideotoolboxContext, session);
    VTDecompressionOutputCallbackRecord cb = {videotoolbox_decoder_callback, VTS(void, internal)};
    *os = VTDecompressionSessionCreate(NULL, s->cm_fmt_desc, (CFDictionaryRef)(uintptr_t)spec,
                                       (CFDictionaryRef)(uintptr_t)attrs, &cb, &s->session);
    return true;
}

bool ff_vive_vts_bytes(uint64_t internal, uint64_t *bytes, uint64_t *size)
{
    VTContext *s = VTS(VTContext, internal);
    *bytes = (uintptr_t)s->bitstream;
    *size = s->bitstream_size;
    return true;
}

bool ff_vive_vts_block(uint64_t bytes, uint64_t size, uint64_t *block, uint64_t *os)
{
    CMBlockBufferRef b = NULL;
    *os = CMBlockBufferCreateWithMemoryBlock(kCFAllocatorDefault, VTS(void, bytes), size,
                                            kCFAllocatorNull, NULL, 0, size, 0, &b);
    *block = (uintptr_t)b;
    return true;
}

bool ff_vive_vts_sample(uint64_t desc, uint64_t block, uint64_t *sample)
{
    CMSampleBufferRef b = NULL;
    CMSampleBufferCreate(kCFAllocatorDefault, (CMBlockBufferRef)(uintptr_t)block, true, NULL, NULL,
                         (CMFormatDescriptionRef)(uintptr_t)desc, 1, 0, NULL, 0, NULL, &b);
    *sample = (uintptr_t)b;
    return true;
}

bool ff_vive_vts_decode(uint64_t instance, uint64_t sample, uint64_t *os)
{
    *os = VTDecompressionSessionDecodeFrame((VTDecompressionSessionRef)(uintptr_t)instance,
                                            (CMSampleBufferRef)(uintptr_t)sample, 0, NULL, NULL);
    return true;
}

bool ff_vive_vts_wait(uint64_t instance, uint64_t *os)
{
    *os = VTDecompressionSessionWaitForAsynchronousFrames((VTDecompressionSessionRef)(uintptr_t)instance);
    return true;
}

bool ff_vive_vts_image(uint64_t internal, uint64_t *pixel)
{
    *pixel = (uintptr_t)VTS(VTContext, internal)->frame;
    return true;
}

bool ff_vive_vts_release_image(uint64_t pixel)
{
    CVPixelBufferRelease((CVPixelBufferRef)(uintptr_t)pixel);
    return true;
}

bool ff_vive_vts_clear_image(uint64_t internal)
{
    VTS(VTContext, internal)->frame = NULL;
    return true;
}

bool ff_vive_vts_retain_image(uint64_t internal, uint64_t pixel)
{
    VTS(VTContext, internal)->frame = CVPixelBufferRetain((CVPixelBufferRef)(uintptr_t)pixel);
    return true;
}

bool ff_vive_vts_restart(uint64_t internal, uint64_t *needed)
{
    *needed = VTS(VTContext, internal)->reconfig_needed;
    return true;
}

bool ff_vive_vts_set_restart(uint64_t internal, uint64_t needed)
{
    VTS(VTContext, internal)->reconfig_needed = needed;
    return true;
}

bool ff_vive_vts_report_image(uint64_t internal, uint64_t os)
{
    VTContext *s = VTS(VTContext, internal);
    av_log(s->logctx, os ? AV_LOG_WARNING : AV_LOG_DEBUG,
           "vt decoder cb: output image buffer is null: %i, reconfig %d\n", (int)os, s->reconfig_needed);
    return true;
}

bool ff_vive_vts_bind(uint64_t codec, uint64_t frame, uint64_t *rc)
{
    *rc = videotoolbox_buffer_create(VTS(AVCodecContext, codec), VTS(AVFrame, frame));
    return true;
}

bool ff_vive_vts_report(uint64_t codec, uint64_t reason, uint64_t value)
{
    void *c = VTS(void, codec);
    int os = (int)value;
    switch (reason) {
    case 0: av_log(c, AV_LOG_ERROR, "hwaccel context is not set\n"); break;
    case 1: av_log(c, AV_LOG_WARNING, "Unknown prores profile %d\n", os); break;
    case 2: av_log(c, AV_LOG_ERROR, "decoder specification creation failed\n"); break;
    case 3: av_log(c, AV_LOG_ERROR, "format description creation failed\n"); break;
    case 4:
        switch (os) {
        case kVTVideoDecoderNotAvailableNowErr: av_log(c, AV_LOG_VERBOSE, "VideoToolbox session not available.\n"); break;
        case kVTVideoDecoderUnsupportedDataFormatErr: av_log(c, AV_LOG_VERBOSE, "VideoToolbox does not support this format.\n"); break;
        case kVTCouldNotFindVideoDecoderErr: av_log(c, AV_LOG_VERBOSE, "VideoToolbox decoder for this format not found.\n"); break;
        case kVTVideoDecoderMalfunctionErr: av_log(c, AV_LOG_VERBOSE, "VideoToolbox malfunction.\n"); break;
        case kVTVideoDecoderBadDataErr: av_log(c, AV_LOG_VERBOSE, "VideoToolbox reported invalid data.\n"); break;
        default: av_log(c, AV_LOG_VERBOSE, "Unknown VideoToolbox session creation error %d\n", os); break;
        }
        break;
    case 5: av_log(c, AV_LOG_VERBOSE, "VideoToolbox decoder needs reconfig, restarting..\n"); break;
    case 6:
        av_log(c, AV_LOG_ERROR, "Failed to decode frame (%s, %d)\n",
               os == kVTVideoDecoderBadDataErr ? "bad data" :
               os == kVTVideoDecoderMalfunctionErr ? "decoder malfunction" :
               os == kVTInvalidSessionErr ? "invalid session" : "unknown", os);
        break;
    }
    return true;
}

int ff_videotoolbox_common_end_frame(AVCodecContext *c, AVFrame *f)
{
    uint64_t rc;
    return vive_vt_session_end((uintptr_t)c, (uintptr_t)f, AVERROR(ENOSYS), AVERROR(EINVAL),
                               AVERROR_INVALIDDATA, AVERROR_UNKNOWN, AVERROR_EXTERNAL, &rc) ? (int)rc : AVERROR_BUG;
}

bool ff_vive_vts_copy_packet(uint64_t codec, uint64_t bytes, uint64_t size, uint64_t *rc)
{
    VTContext *s = VTS(AVCodecContext, codec)->internal->hwaccel_priv_data;
    *rc = ff_videotoolbox_buffer_copy(s, VTS(const uint8_t, bytes), size);
    return true;
}

bool ff_vive_vts_reset_packet(uint64_t codec)
{
    VTContext *s = VTS(AVCodecContext, codec)->internal->hwaccel_priv_data;
    s->bitstream_size = 0;
    return true;
}

static int vt_copy_codec(AVCodecContext *ctx, const uint8_t *bytes, uint32_t size, int paired, int first)
{
    uint64_t rc;
    return vive_vt_codec_packet((uintptr_t)ctx, (uintptr_t)bytes, size, paired, first, &rc) ? (int)rc : AVERROR_BUG;
}

static int vt_finish_codec(AVCodecContext *ctx, AVFrame *frame, int paired, int first, int clear)
{
    uint64_t rc;
    return vive_vt_codec_finish((uintptr_t)ctx, (uintptr_t)frame, paired, first, clear, AVERROR(ENOSYS),
                                AVERROR(EINVAL), AVERROR_INVALIDDATA, AVERROR_UNKNOWN,
                                AVERROR_EXTERNAL, &rc) ? (int)rc : AVERROR_BUG;
}
