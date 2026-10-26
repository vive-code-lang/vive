/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "host.h"
#ifdef VIVE_WITH_QOI_PIPE
#include "../upstream/qoi_frame.h"
#endif

#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/common.h>
#include <libavutil/imgutils.h>
#include <libavutil/log.h>
#include <libavutil/mem.h>
#include <libavutil/pixdesc.h>

/* The CLI supplies paths; only the private checked module can mint and use handles. */
extern bool vive_transcode(uint64_t pixfmt, uint64_t limit, uint64_t *frames);
#ifdef VIVE_WITH_HFLIP
extern bool vive_hflip_row(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                           uint64_t pixels, uint64_t pixel_bytes, uint64_t *written);
#endif

struct Command {
    const char *input, *output;
    bool overwrite, hflip, qoi, reported;
#ifdef VIVE_TRANSCODE_TESTS
    bool trace;
    const char *failure;
    unsigned occurrence;
#endif
};
static _Thread_local struct Command command;

struct VideoOutput {
    FILE *file;
    uint8_t *packed;
    unsigned capacity;
#ifdef VIVE_WITH_QOI_PIPE
    uint8_t *packet;
    unsigned packet_capacity;
    int qoi_width, qoi_height;
    bool qoi_linear;
#endif
};

#ifdef VIVE_TRANSCODE_TESTS
static void event(const char *action, const char *site, uint64_t handle, int value)
{
    if (command.trace)
        fprintf(stderr, "VIVE_TRANSCODE %s %s %" PRIx64 " %d\n", action, site, handle, value);
}

static bool inject(const char *site, uint64_t handle)
{
    const char *spec = command.failure;
    size_t n = strlen(site);
    if (!spec || strncmp(site, spec, n) || spec[n] != ':')
        return false;
    if (++command.occurrence != strtoul(spec + n + 1, NULL, 10))
        return false;
    event("reject", site, handle, command.occurrence);
    return true;
}

static void check_packet(const AVPacket *p)
{
    if (p->buf || p->data || p->size || p->side_data || p->opaque_ref)
        event("dirty", "packet", (uintptr_t)p, 0);
}

static void check_frame(const AVFrame *f)
{
    if (f->data[0] || f->buf[0] || f->nb_extended_buf || f->nb_side_data || f->opaque_ref)
        event("dirty", "frame", (uintptr_t)f, 0);
}
#else
#define event(action, site, handle, value) ((void)0)
#define inject(site, handle) false
#define check_packet(packet) ((void)0)
#define check_frame(frame) ((void)0)
#endif

static bool failure(const char *operation, int code)
{
    char text[AV_ERROR_MAX_STRING_SIZE];
    av_strerror(code, text, sizeof(text));
    fprintf(stderr, "vive-ffmpeg: %s: %s\n", operation, text);
    command.reported = true;
    return false;
}

static bool cleanup(const char *site, uint64_t handle)
{
    return !inject(site, handle) || failure(site, AVERROR(EIO));
}

/* Return only the refusal word on false. Keep native results distinct from injections. */
static bool result(const char *operation, uint64_t handle, int rc, uint64_t *why)
{
    if (rc >= 0) {
        event(operation, "ok", handle, rc);
        return true;
    }
    *why = rc == AVERROR_EOF ? 0 : rc == AVERROR(EAGAIN) ? 1 : 2;
    event(operation, *why == 0 ? "eof" : *why == 1 ? "again" : "error", handle, rc);
    return *why == 2 ? failure(operation, rc) : false;
}

static bool injected_io(const char *operation, uint64_t *why)
{
    *why = 2;
    return failure(operation, AVERROR(EIO));
}

bool vt_input_open(uint64_t *out)
{
    AVFormatContext *ctx = NULL;
    AVDictionary *options = NULL;
    if (inject("input_open", 0))
        return failure("open input", AVERROR(EIO));
    int rc = av_dict_set(&options, "protocol_whitelist", "file,pipe", 0);
    if (rc >= 0)
        rc = avformat_open_input(&ctx, command.input, NULL, &options);
    av_dict_free(&options);
    if (rc < 0)
        return failure(command.input, rc);
    *out = (uintptr_t)ctx;
    event("acquire", "input", *out, 0);
    return true;
}

bool vt_input_streams(uint64_t input, uint64_t *count)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    int rc = inject("input_streams", input) ? AVERROR(EIO) : avformat_find_stream_info(ctx, NULL);
    if (rc < 0)
        return failure("discover streams", rc);
    *count = ctx->nb_streams;
    return true;
}

bool vt_stream_video(uint64_t input, uint64_t index, uint64_t *is_video)
{
    const AVFormatContext *ctx = (const AVFormatContext *)(uintptr_t)input;
    if (inject("stream_video", input))
        return failure("inspect stream", AVERROR(EIO));
    if (index >= ctx->nb_streams)
        return failure("stream index", AVERROR_STREAM_NOT_FOUND);
    *is_video = ctx->streams[index]->codecpar->codec_type == AVMEDIA_TYPE_VIDEO;
    return true;
}

bool vt_input_close(uint64_t input)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    avformat_close_input(&ctx);
    event("release", "input", input, 0);
    return cleanup("input_close", input);
}

bool vt_decoder_open(uint64_t input, uint64_t index, uint64_t *out)
{
    const AVFormatContext *ctx = (const AVFormatContext *)(uintptr_t)input;
    if (index >= ctx->nb_streams)
        return failure("decoder stream", AVERROR_STREAM_NOT_FOUND);
    const AVStream *stream = ctx->streams[index];
    const AVCodec *codec = avcodec_find_decoder(stream->codecpar->codec_id);
    if (!codec)
        return failure("find decoder", AVERROR_DECODER_NOT_FOUND);
    AVCodecContext *dec = inject("decoder_alloc", 0) ? NULL : avcodec_alloc_context3(codec);
    if (!dec)
        return failure("allocate decoder", AVERROR(ENOMEM));
    uint64_t handle = (uintptr_t)dec;
    event("acquire", "decoder", handle, 0);
    int rc = inject("decoder_params", handle) ? AVERROR(EIO) :
             avcodec_parameters_to_context(dec, stream->codecpar);
    if (rc >= 0) {
        dec->pkt_timebase = stream->time_base;
        dec->thread_count = 1;
        rc = inject("decoder_open", handle) ? AVERROR(EIO) : avcodec_open2(dec, codec, NULL);
    }
    if (rc < 0) {
        avcodec_free_context(&dec);
        event("release", "decoder", handle, 0);
        return failure("open decoder", rc);
    }
    *out = handle;
    event("native", "decoder", handle, codec->id);
    return true;
}

bool vt_decoder_close(uint64_t decoder)
{
    AVCodecContext *dec = (AVCodecContext *)(uintptr_t)decoder;
    avcodec_free_context(&dec);
    event("release", "decoder", decoder, 0);
    return cleanup("decoder_close", decoder);
}

static const char *file_path(const char *url)
{
    return strncmp(url, "file:", 5) == 0 ? url + 5 : url;
}

static FILE *open_output(void)
{
    bool standard = strcmp(command.output, "-") == 0 || strcmp(command.output, "pipe:1") == 0;
    const char *path = file_path(command.output);
    struct stat in, out;
    int stat_in = strcmp(command.input, "pipe:0") == 0 ? fstat(STDIN_FILENO, &in) :
                                                        stat(file_path(command.input), &in);
    int stat_out = standard ? fstat(STDOUT_FILENO, &out) : stat(path, &out);
    if (!stat_in && !stat_out && S_ISREG(in.st_mode) &&
        in.st_dev == out.st_dev && in.st_ino == out.st_ino) {
        errno = EINVAL;
        return NULL;
    }
    if (!standard)
        return fopen(path, command.overwrite ? "wb" : "wbx");
    int fd = dup(STDOUT_FILENO);
    if (fd < 0)
        return NULL;
    FILE *file = fdopen(fd, "wb");
    if (!file)
        close(fd);
    return file;
}

bool vt_output_open(uint64_t *out)
{
    if (inject("output_open", 0))
        return failure("open output", AVERROR(EIO));
    struct VideoOutput *output = av_mallocz(sizeof(*output));
    if (!output)
        return failure("allocate output", AVERROR(ENOMEM));
    output->file = open_output();
    if (!output->file) {
        int rc = AVERROR(errno);
        av_free(output);
        return failure(command.output, rc);
    }
    *out = (uintptr_t)output;
    event("acquire", "output", *out, 0);
    return true;
}

bool vt_output_close(uint64_t handle)
{
    struct VideoOutput *output = (struct VideoOutput *)(uintptr_t)handle;
    int rc = fclose(output->file) ? AVERROR(errno) : 0;
    av_free(output->packed);
#ifdef VIVE_WITH_QOI_PIPE
    av_free(output->packet);
#endif
    av_free(output);
    event("release", "output", handle, rc);
    return rc < 0 ? failure("close output", rc) : cleanup("output_close", handle);
}

bool vt_packet_alloc(uint64_t *out)
{
    AVPacket *pkt = inject("packet_alloc", 0) ? NULL : av_packet_alloc();
    if (!pkt)
        return failure("allocate packet", AVERROR(ENOMEM));
    *out = (uintptr_t)pkt;
    event("acquire", "packet", *out, 0);
    return true;
}

bool vt_frame_alloc(uint64_t *out)
{
    AVFrame *frame = inject("frame_alloc", 0) ? NULL : av_frame_alloc();
    if (!frame)
        return failure("allocate frame", AVERROR(ENOMEM));
    *out = (uintptr_t)frame;
    event("acquire", "frame", *out, 0);
    return true;
}

bool vt_read(uint64_t input, uint64_t packet, uint64_t *stream, uint64_t *why)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    AVPacket *pkt = (AVPacket *)(uintptr_t)packet;
    check_packet(pkt);
    if (inject("read", packet))
        return injected_io("read", why);
    int rc = av_read_frame(ctx, pkt);
    if (rc < 0) {
        check_packet(pkt);
        if (rc == AVERROR_EOF && ctx->pb && ctx->pb->error < 0)
            rc = ctx->pb->error;
        return result("read", packet, rc, why);
    }
    *stream = pkt->stream_index;
    event("read", "ok", packet, pkt->stream_index);
    return true;
}

bool vt_send(uint64_t decoder, uint64_t packet, uint64_t *why)
{
    const AVPacket *pkt = (const AVPacket *)(uintptr_t)packet;
    if (inject("send", packet))
        return injected_io("send", why);
    if (pkt->flags & AV_PKT_FLAG_CORRUPT) {
        event("invalid", "packet", packet, pkt->flags);
        *why = 2;
        return failure("corrupt input packet", AVERROR_INVALIDDATA);
    }
    return result("send", packet, avcodec_send_packet((AVCodecContext *)(uintptr_t)decoder, pkt), why);
}

bool vt_send_eof(uint64_t decoder, uint64_t *why)
{
    if (inject("flush", decoder))
        return injected_io("flush", why);
    return result("flush", decoder, avcodec_send_packet((AVCodecContext *)(uintptr_t)decoder, NULL), why);
}

bool vt_receive(uint64_t decoder, uint64_t frame, uint64_t *why)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    check_frame(f);
    if (inject("receive", frame))
        return injected_io("receive", why);
    int rc = avcodec_receive_frame((AVCodecContext *)(uintptr_t)decoder, f);
    if (rc < 0 && rc != AVERROR(EAGAIN) && rc != AVERROR_EOF)
        av_frame_unref(f); /* A decoder error may have attached partial frame data. */
    if (rc < 0)
        check_frame(f);
    return result("receive", frame, rc, why);
}

bool vt_packet_unref(uint64_t handle)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)handle;
    av_packet_unref(pkt);
    check_packet(pkt);
    event("unref", "packet", handle, 0);
    return cleanup("packet_unref", handle);
}

bool vt_frame_unref(uint64_t handle)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)handle;
    av_frame_unref(frame);
    check_frame(frame);
    event("unref", "frame", handle, 0);
    return cleanup("frame_unref", handle);
}

bool vt_packet_free(uint64_t handle)
{
    AVPacket *pkt = (AVPacket *)(uintptr_t)handle;
    check_packet(pkt);
    av_packet_free(&pkt);
    event("release", "packet", handle, 0);
    return cleanup("packet_free", handle);
}

bool vt_frame_free(uint64_t handle)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)handle;
    check_frame(frame);
    av_frame_free(&frame);
    event("release", "frame", handle, 0);
    return cleanup("frame_free", handle);
}

static int pack_frame(uint8_t *dst, int size, const AVFrame *f, enum AVPixelFormat format)
{
#ifdef VIVE_WITH_HFLIP
    if (command.hflip) {
        uint8_t *planes[4];
        int stride[4];
        int rc = av_image_fill_arrays(planes, stride, dst, format, f->width, f->height, 1);
        if (rc < 0)
            return rc;
        int count = format == AV_PIX_FMT_RGB24 ? 1 : 3;
        int pixel_bytes = format == AV_PIX_FMT_RGB24 ? 3 : 1;
        for (int p = 0; p < count; ++p) {
            int rows = p ? AV_CEIL_RSHIFT(f->height, 1) : f->height;
            int pixels = stride[p] / pixel_bytes;
            for (int y = 0; y < rows; ++y) {
                uint64_t written;
                const uint8_t *src = f->data[p] + (ptrdiff_t)y * f->linesize[p];
                uint8_t *row = planes[p] + (ptrdiff_t)y * stride[p];
                if (inject("hflip_row", (uintptr_t)f))
                    return AVERROR(EIO);
                if (!vive_hflip_row(src, stride[p], row, stride[p], pixels, pixel_bytes, &written) ||
                    written != (uint64_t)stride[p])
                    return AVERROR_INVALIDDATA;
                event("filter", "row", (uintptr_t)f, p);
            }
        }
        return size;
    }
#endif
    return av_image_copy_to_buffer(dst, size, (const uint8_t *const *)f->data,
                                   f->linesize, format, f->width, f->height, 1);
}

static int prepare_packed(struct VideoOutput *out, int size, const AVFrame *f, enum AVPixelFormat format)
{
    av_fast_malloc(&out->packed, &out->capacity, size);
    if (!out->packed)
        return AVERROR(ENOMEM);
    return pack_frame(out->packed, size, f, format);
}

#ifdef VIVE_WITH_QOI_PIPE
static bool encode_qoi(struct VideoOutput *out, const AVFrame *f, const uint8_t **bytes, int *size)
{
    if (out->qoi_width && (out->qoi_width != f->width || out->qoi_height != f->height)) {
        fprintf(stderr, "vive-ffmpeg: QOI frame dimensions changed from %dx%d to %dx%d\n",
                out->qoi_width, out->qoi_height, f->width, f->height);
        command.reported = true;
        return false;
    }
    ViveQOIPlane plane;
    AVBufferRef *backing = av_frame_get_plane_buffer(f, 0);
    if (!backing || !vive_qoi_plane(f->width, f->height, f->linesize[0], 3, &plane))
        return failure("QOI input plane", AVERROR_INVALIDDATA);
    uintptr_t first = (uintptr_t)f->data[0], start = (uintptr_t)backing->data;
    if (first < start || first - start < plane.before)
        return failure("QOI input plane", AVERROR_INVALIDDATA);
    size_t offset = first - start - plane.before;
    if (offset > backing->size || plane.span > backing->size - offset)
        return failure("QOI input plane", AVERROR_INVALIDDATA);
    const uint8_t *src = backing->data + offset;
    if (command.hflip) {
        int rc = prepare_packed(out, *size, f, AV_PIX_FMT_RGB24);
        if (rc < 0)
            return failure("horizontal flip", rc);
        src = out->packed;
        plane = (ViveQOIPlane){ .span = *size, .stride = (uint64_t)f->width * 3 };
    }

    uint64_t pixels = (uint64_t)f->width * f->height;
    if (pixels > (INT_MAX - 22) / 4)
        return failure("QOI packet size", AVERROR(EINVAL));
    int capacity = 22 + (int)pixels * 4;
    av_fast_malloc(&out->packet, &out->packet_capacity, capacity);
    if (!out->packet)
        return failure("allocate QOI packet", AVERROR(ENOMEM));
    bool linear = out->qoi_width ? out->qoi_linear : f->color_trc == AVCOL_TRC_LINEAR;
    size_t room = inject("qoi_encode", (uintptr_t)f) ? 22 : capacity;
    uint64_t written;
    event("encode", "input", (uintptr_t)f, plane.reverse ? -(int64_t)plane.stride : (int64_t)plane.stride);
    if (!vive_qoi_encode_frame(src, plane.span, out->packet, room, f->width, f->height,
                               plane.stride, 3, plane.reverse, linear, &written) ||
        written < 23 || written > room) {
        event("encode", "refused", (uintptr_t)f, 0);
        return failure("QOI encoder", AVERROR_EXTERNAL);
    }
    if (!out->qoi_width) {
        /* FFmpeg configures the output encoder from the first displayed frame. */
        out->qoi_width = f->width;
        out->qoi_height = f->height;
        out->qoi_linear = linear;
    }
    *bytes = out->packet;
    *size = (int)written;
    event("encode", "qoi", (uintptr_t)f, *size);
    return true;
}
#endif

static bool publish_frame(struct VideoOutput *out, const uint8_t *bytes, int size, const char *mode)
{
    if (fwrite(bytes, 1, size, out->file) != (size_t)size || (command.qoi && fflush(out->file)))
        return failure("write frame", AVERROR(errno ? errno : EIO));
    event("write", mode, (uintptr_t)out, size);
    return true;
}

bool vt_write(uint64_t handle, uint64_t frame, uint64_t pixfmt)
{
    struct VideoOutput *out = (struct VideoOutput *)(uintptr_t)handle;
    const AVFrame *f = (const AVFrame *)(uintptr_t)frame;
    enum AVPixelFormat format = pixfmt == 0 ? AV_PIX_FMT_RGB24 : AV_PIX_FMT_YUV420P;
    if (inject("write", handle))
        return failure("write", AVERROR(EIO));
    if (f->decode_error_flags || (f->flags & AV_FRAME_FLAG_CORRUPT))
        return failure("corrupt decoded frame", AVERROR_INVALIDDATA);
    if (f->format != format) {
        fprintf(stderr, "vive-ffmpeg: decoded %s, requested %s; format conversion is unavailable\n",
                av_get_pix_fmt_name(f->format), av_get_pix_fmt_name(format));
        command.reported = true;
        return false;
    }
    int size = av_image_get_buffer_size(format, f->width, f->height, 1);
    if (size < 0)
        return failure("raw frame size", size);
    bool packed = !command.hflip && format == AV_PIX_FMT_RGB24 && f->linesize[0] == 3 * f->width;
    event("layout", "stride", frame, f->linesize[0]);
    const uint8_t *bytes = f->data[0];
#ifdef VIVE_WITH_QOI_PIPE
    if (command.qoi) {
        if (!encode_qoi(out, f, &bytes, &size))
            return false;
        return publish_frame(out, bytes, size, "qoi");
    }
#endif
    if (!packed) {
        int rc = prepare_packed(out, size, f, format);
        if (rc < 0)
            return failure("pack image", rc);
        bytes = out->packed;
    }
    return publish_frame(out, bytes, size, command.hflip ? "hflip" : packed ? "packed" : "planes");
}

static int run_command(const char *input, const char *output, bool overwrite, uint64_t pixfmt,
                       uint64_t limit, bool hflip, bool qoi)
{
    struct sigaction previous, ignore = { .sa_handler = SIG_IGN };
    uint64_t frames;
    sigemptyset(&ignore.sa_mask);
    if (sigaction(SIGPIPE, &ignore, &previous) != 0) {
        perror("vive-ffmpeg: SIGPIPE");
        return 1;
    }
    command = (struct Command){ .input = strcmp(input, "-") == 0 ? "pipe:0" : input,
                                .output = output, .overwrite = overwrite, .hflip = hflip, .qoi = qoi };
#ifdef VIVE_TRANSCODE_TESTS
    command.trace = getenv("VIVE_TRANSCODE_TRACE") != NULL;
    command.failure = getenv("VIVE_TRANSCODE_FAIL");
#endif
    int level = av_log_get_level();
    av_log_set_level(AV_LOG_ERROR);
    bool ok = vive_transcode(pixfmt, limit, &frames);
    av_log_set_level(level);
    sigaction(SIGPIPE, &previous, NULL);
    if (!ok && !command.reported)
        fputs("vive-ffmpeg: native video transcode refused\n", stderr);
    return ok && !command.reported ? 0 : 1;
}

int vt_run_command(const char *input, const char *output, bool overwrite, uint64_t pixfmt, uint64_t limit)
{
    return run_command(input, output, overwrite, pixfmt, limit, false, false);
}

#ifdef VIVE_WITH_HFLIP
int vt_run_hflip_command(const char *input, const char *output, bool overwrite, uint64_t pixfmt,
                         uint64_t limit)
{
    return run_command(input, output, overwrite, pixfmt, limit, true, false);
}
#endif

#ifdef VIVE_WITH_QOI_PIPE
int vt_run_qoi_command(const char *input, const char *output, bool overwrite, uint64_t limit, bool hflip)
{
    return run_command(input, output, overwrite, 0, limit, hflip, true);
}
#endif
