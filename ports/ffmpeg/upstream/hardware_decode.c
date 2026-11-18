/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Download each public decoder frame at its native dimensions. This also
 * exercises resolution changes and preserves the output prefix on error.
 * Device-context codecs use this client directly. An ad-hoc decoder such as
 * legacy D3D11VA_VLD needs a caller-supplied SDK decoder and surface pool. */
#include <stdio.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/hwcontext.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

static enum AVPixelFormat hardware_format(AVCodecContext *codec, const enum AVPixelFormat *formats)
{
    for (; *formats != AV_PIX_FMT_NONE; formats++)
        if (*formats == *(const enum AVPixelFormat *)codec->opaque) return *formats;
    return AV_PIX_FMT_NONE;
}

static int download(AVFrame *frame, AVFrame *sw, enum AVPixelFormat wanted, unsigned *frames, uint64_t *bytes)
{
    if (frame->format != wanted) return AVERROR(ENOSYS);
    int ret = av_hwframe_transfer_data(sw, frame, 0);
    if (ret < 0) return ret;
    int size = av_image_get_buffer_size(sw->format, frame->width, frame->height, 1);
    if (size < 0) return size;
    uint8_t *packed = av_malloc(size);
    if (!packed) return AVERROR(ENOMEM);
    ret = av_image_copy_to_buffer(packed, size, (const uint8_t *const *)sw->data,
                                  sw->linesize, sw->format, frame->width, frame->height, 1);
    if (ret >= 0) {
        uint32_t desc[] = { frame->width, frame->height, sw->format, size };
        if (fwrite(desc, sizeof(desc), 1, stdout) != 1 || fwrite(packed, size, 1, stdout) != 1)
            ret = AVERROR(EIO);
        else { (*frames)++; *bytes += size; }
    }
    av_free(packed);
    av_frame_unref(sw);
    return ret < 0 ? ret : 0;
}
int main(int argc, char **argv)
{
    if (argc != 6) {
        fprintf(stderr, "usage: hardware-decode DECODER DEVICE-TYPE PIXEL-FORMAT DEVICE|- INPUT\n");
        return 2;
    }
    enum AVHWDeviceType type = av_hwdevice_find_type_by_name(argv[2]);
    enum AVPixelFormat wanted = av_get_pix_fmt(argv[3]);
    const char *device_name = strcmp(argv[4], "-") ? argv[4] : NULL;
    if (type == AV_HWDEVICE_TYPE_NONE || wanted == AV_PIX_FMT_NONE) return 2;
#ifdef _WIN32
    _setmode(_fileno(stdout), _O_BINARY);
#endif
    AVBufferRef *device = NULL;
    AVFormatContext *input = NULL;
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    if (!codec) return 2;
    AVCodecContext *c = avcodec_alloc_context3(codec);
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc(), *sw = av_frame_alloc();
    unsigned frames = 0;
    uint64_t bytes = 0;
    const char *stage = "device";
    av_log_set_level(AV_LOG_QUIET);
    int ret = av_hwdevice_ctx_create(&device, type, device_name, NULL, 0);
    if (ret < 0) goto done;
    stage = "demux";
    if ((ret = avformat_open_input(&input, argv[5], NULL, NULL)) < 0 ||
        (ret = avformat_find_stream_info(input, NULL)) < 0) goto done;
    int video = av_find_best_stream(input, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
    if (video < 0) { ret = video; goto done; }
    stage = "open";
    if ((ret = avcodec_parameters_to_context(c, input->streams[video]->codecpar)) < 0) goto done;
    c->opaque = &wanted;
    c->get_format = hardware_format;
    c->hw_device_ctx = av_buffer_ref(device);
    c->thread_count = 1;
    if ((ret = avcodec_open2(c, codec, NULL)) < 0) goto done;
    for (;;) {
        ret = av_read_frame(input, packet);
        int eof = ret == AVERROR_EOF;
        if (ret < 0 && !eof) { stage = "read"; goto done; }
        if (!eof && packet->stream_index != video) { av_packet_unref(packet); continue; }
        stage = "send";
        ret = avcodec_send_packet(c, eof ? NULL : packet);
        av_packet_unref(packet);
        if (ret < 0) goto done;
        stage = "receive";
        while ((ret = avcodec_receive_frame(c, frame)) >= 0) {
            stage = "transfer";
            ret = download(frame, sw, wanted, &frames, &bytes);
            av_frame_unref(frame);
            if (ret < 0) goto done;
            stage = "receive";
        }
        if (ret == AVERROR_EOF || (eof && ret == AVERROR(EAGAIN))) break;
        if (ret != AVERROR(EAGAIN)) goto done;
    }
    stage = "complete"; ret = 0;
done:
    fprintf(stderr, "%s %d, %u frames, %"PRIu64" pixel bytes\n", stage, ret, frames, bytes);
    avcodec_free_context(&c); avformat_close_input(&input); av_packet_free(&packet);
    av_frame_free(&sw); av_frame_free(&frame); av_buffer_unref(&device);
    return ret < 0;
}
