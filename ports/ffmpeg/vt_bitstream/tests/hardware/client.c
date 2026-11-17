/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Decode through FFmpeg, observe the CoreVideo frame and ask the active
 * VideoToolbox session whether hardware actually decoded it. The session
 * pointer is read from the pinned FFmpeg 8.1.1 adapter. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/internal.h"
#include "libavcodec/vt_internal.h"
#include "libavformat/avformat.h"
#include "libavutil/error.h"
#include "libavutil/hwcontext.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

static enum AVPixelFormat format(AVCodecContext *c, const enum AVPixelFormat *p)
{
    for (; *p != AV_PIX_FMT_NONE; p++)
        if (*p == AV_PIX_FMT_VIDEOTOOLBOX) return *p;
    return AV_PIX_FMT_NONE;
}

struct Result {
    unsigned frames, hardware;
    int allow_software;
    uint64_t bytes;
};

static int emit(AVCodecContext *c, AVFrame *frame, AVFrame *plain, struct Result *result)
{
    if (frame->format != AV_PIX_FMT_VIDEOTOOLBOX || !frame->hw_frames_ctx || !frame->data[3])
        return AVERROR_INVALIDDATA;
    VTContext *vt = c->internal->hwaccel_priv_data;
    if (!vt || !vt->vt_ctx || !vt->vt_ctx->session) return AVERROR_EXTERNAL;
    CFTypeRef property = NULL;
    OSStatus rc = VTSessionCopyProperty(vt->vt_ctx->session,
        kVTDecompressionPropertyKey_UsingHardwareAcceleratedVideoDecoder, kCFAllocatorDefault, &property);
    if (rc || !property) {
        fprintf(stderr, "VT hardware property status %d\n", (int)rc);
        return AVERROR_EXTERNAL;
    }
    int hw = CFGetTypeID(property) == CFBooleanGetTypeID() && CFBooleanGetValue(property);
    CFRelease(property);
    if (!hw && !result->allow_software) return AVERROR_EXTERNAL;
    int status = av_hwframe_transfer_data(plain, frame, 0);
    if (status < 0) return status;
    int size = av_image_get_buffer_size(plain->format, plain->width, plain->height, 1);
    if (size < 0) return size;
    uint8_t *buffer = av_malloc(size);
    if (!buffer) return AVERROR(ENOMEM);
    int written = av_image_copy_to_buffer(buffer, size, (const uint8_t *const *)plain->data,
        plain->linesize, plain->format, plain->width, plain->height, 1);
    if (written == size) {
        int32_t fields[] = { frame->width, frame->height, plain->format, frame->flags,
            frame->pict_type, frame->color_range, frame->color_primaries,
            frame->color_trc, frame->colorspace, size };
        int64_t times[] = { frame->pts, frame->duration };
        if (fwrite(fields, 1, sizeof(fields), stdout) != sizeof(fields) ||
            fwrite(times, 1, sizeof(times), stdout) != sizeof(times) ||
            fwrite(buffer, 1, size, stdout) != (size_t)size) written = AVERROR(EIO);
        else {
            result->frames++;
            result->hardware += hw;
            result->bytes += size;
        }
    }
    av_free(buffer);
    av_frame_unref(plain);
    return written < 0 ? written : 0;
}

static int drain(AVCodecContext *c, AVFrame *frame, AVFrame *plain, struct Result *result)
{
    int rc;
    while ((rc = avcodec_receive_frame(c, frame)) >= 0) {
        rc = emit(c, frame, plain, result);
        av_frame_unref(frame);
        if (rc < 0) return rc;
    }
    return rc == AVERROR(EAGAIN) || rc == AVERROR_EOF ? 0 : rc;
}

int main(int argc, char **argv)
{
    struct Result result = { .allow_software = argc == 3 && !strcmp(argv[1], "--allow-software") };
    if (argc != 2 && !result.allow_software) return 1;
    AVFormatContext *input = NULL;
    AVCodecContext *c = NULL;
    AVBufferRef *device = NULL;
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc(), *plain = av_frame_alloc();
    av_log_set_level(AV_LOG_ERROR);
    int rc = avformat_open_input(&input, argv[argc - 1], NULL, NULL);
    if (rc < 0 || (rc = avformat_find_stream_info(input, NULL)) < 0) goto done;
    const AVCodec *decoder = NULL;
    int stream = av_find_best_stream(input, AVMEDIA_TYPE_VIDEO, -1, -1, &decoder, 0);
    if (stream < 0) { rc = stream; goto done; }
    if (!decoder) { rc = AVERROR_DECODER_NOT_FOUND; goto done; }
    c = avcodec_alloc_context3(decoder);
    if ((rc = avcodec_parameters_to_context(c, input->streams[stream]->codecpar)) < 0) goto done;
    if ((rc = av_hwdevice_ctx_create(&device, AV_HWDEVICE_TYPE_VIDEOTOOLBOX, NULL, NULL, 0)) < 0) goto done;
    c->get_format = format;
    c->thread_count = 1;
    c->hw_device_ctx = av_buffer_ref(device);
    if ((rc = avcodec_open2(c, decoder, NULL)) < 0) goto done;
    for (;;) {
        rc = av_read_frame(input, packet);
        if (rc == AVERROR_EOF) break;
        if (rc < 0) goto done;
        if (packet->stream_index == stream) {
            rc = avcodec_send_packet(c, packet);
            if (rc < 0 || (rc = drain(c, frame, plain, &result)) < 0) goto done;
        }
        av_packet_unref(packet);
    }
    rc = avcodec_send_packet(c, NULL);
    if (rc >= 0) rc = drain(c, frame, plain, &result);
done:
    fprintf(stderr, "status=%d frames=%u hardware=%u bytes=%" PRIu64 "\n", rc, result.frames, result.hardware, result.bytes);
    av_frame_free(&plain);
    av_frame_free(&frame);
    av_packet_free(&packet);
    avcodec_free_context(&c);
    av_buffer_unref(&device);
    avformat_close_input(&input);
    return rc < 0 || !result.frames;
}
