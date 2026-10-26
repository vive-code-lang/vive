/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "host.h"

#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/error.h>
#include <libavutil/mem.h>

extern bool vive_remux(uint64_t audio_mode, uint64_t copyinkf, uint64_t *packets);

struct Command {
    const char *input, *output;
    bool overwrite, reported;
#ifdef VIVE_REMUX_TESTS
    const char *failure;
    unsigned occurrence;
    bool trace;
#endif
};
static _Thread_local struct Command command;

struct Output {
    AVFormatContext *ctx;
    int64_t audio_delta;
    int fd;
};

#ifdef VIVE_REMUX_TESTS
static void event(const char *action, const char *site, uint64_t id, int64_t value)
{
    if (command.trace)
        fprintf(stderr, "VIVE_REMUX %s %s %" PRIx64 " %" PRId64 "\n", action, site, id, value);
}

static bool inject(const char *site, uint64_t id)
{
    size_t n = strlen(site);
    const char *spec = command.failure;
    if (!spec || strncmp(spec, site, n) || spec[n] != ':' ||
        ++command.occurrence != strtoul(spec + n + 1, NULL, 10)) return false;
    event("reject", site, id, command.occurrence);
    return true;
}

static void empty(const char *site, const AVPacket *p)
{
    bool clean = !p->buf && !p->data && !p->size && !p->side_data_elems && !p->opaque_ref;
    event(clean ? "empty" : "dirty", site, (uintptr_t)p, 0);
}
#else
#define event(action, site, id, value) ((void)0)
#define inject(site, id) false
#define empty(site, p) ((void)0)
#endif

static bool failure(const char *site, int rc)
{
    if (!command.reported) {
        char message[AV_ERROR_MAX_STRING_SIZE];
        av_strerror(rc, message, sizeof message);
        fprintf(stderr, "vive-ffmpeg: %s: %s\n", site, message);
        command.reported = true;
    }
    return false;
}

bool vm_input_open(uint64_t *out)
{
    AVFormatContext *ctx = NULL;
    AVDictionary *opts = NULL;
    int rc = inject("input_open", 0) ? AVERROR(EIO) :
             av_dict_set(&opts, "protocol_whitelist", "file,pipe", 0);
    if (rc >= 0) rc = avformat_open_input(&ctx, command.input, NULL, &opts);
    av_dict_free(&opts);
    if (rc < 0) return failure("open input", rc);
    *out = (uintptr_t)ctx;
    event("acquire", "input", *out, 0);
    return true;
}

bool vm_input_streams(uint64_t input, uint64_t *count)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    int rc = inject("input_streams", input) ? AVERROR(EIO) : avformat_find_stream_info(ctx, NULL);
    if (rc < 0) return failure("discover input streams", rc);
    *count = ctx->nb_streams;
    return true;
}

bool vm_stream_kind(uint64_t input, uint64_t index, uint64_t *kind)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    if (inject("stream_kind", input)) return failure("inspect stream", AVERROR(EIO));
    if (index >= ctx->nb_streams) return failure("stream index", AVERROR_STREAM_NOT_FOUND);
    enum AVMediaType type = ctx->streams[index]->codecpar->codec_type;
    *kind = type == AVMEDIA_TYPE_VIDEO ? 1 : type == AVMEDIA_TYPE_AUDIO ? 2 : 0;
    return true;
}

bool vm_output_new(uint64_t *out)
{
    struct Output *o = inject("output_new", 0) ? NULL : av_mallocz(sizeof *o);
    if (!o) return failure("allocate output", AVERROR(ENOMEM));
    o->fd = -1;
    o->audio_delta = AV_NOPTS_VALUE;
    int rc = avformat_alloc_output_context2(&o->ctx, NULL, "matroska", command.output);
    if (rc < 0) { av_free(o); return failure("allocate Matroska context", rc); }
    *out = (uintptr_t)o;
    event("acquire", "output", *out, 0);
    return true;
}

bool vm_add_stream(uint64_t input, uint64_t output, uint64_t index, uint64_t *dest)
{
    AVFormatContext *in = (AVFormatContext *)(uintptr_t)input;
    struct Output *o = (struct Output *)(uintptr_t)output;
    if (index >= in->nb_streams) return failure("index for stream copy", AVERROR_STREAM_NOT_FOUND);
    const AVStream *src = in->streams[index];
    if (!o->ctx->nb_streams) {
        int rc = av_dict_copy(&o->ctx->metadata, in->metadata, 0);
        if (rc < 0) return failure("copy container metadata", rc);
    }
    AVStream *dst = inject("add_stream", output) ? NULL : avformat_new_stream(o->ctx, NULL);
    if (!dst) return failure("allocate output stream", AVERROR(ENOMEM));
    int rc = avcodec_parameters_copy(dst->codecpar, src->codecpar);
    if (rc >= 0) rc = av_dict_copy(&dst->metadata, src->metadata, 0);
    if (rc < 0) return failure("copy stream parameters", rc);
    const struct AVCodecTag *const *tags = o->ctx->oformat->codec_tag;
    unsigned tag;
    if (tags && av_codec_get_id(tags, dst->codecpar->codec_tag) != dst->codecpar->codec_id &&
        av_codec_get_tag2(tags, dst->codecpar->codec_id, &tag)) dst->codecpar->codec_tag = 0;
    dst->time_base = src->time_base;
    dst->avg_frame_rate = src->avg_frame_rate;
    dst->sample_aspect_ratio = src->sample_aspect_ratio;
    dst->disposition = src->disposition;
    *dest = (uint64_t)dst->index;
    event("add", "stream", output, (int64_t)index);
    return true;
}

static const char *file_path(const char *url)
{
    return !strncmp(url, "file:", 5) ? url + 5 : url;
}

static int write_io(void *opaque, const uint8_t *buf, int size)
{
    struct Output *o = opaque;
    if (inject("io_write", (uintptr_t)o)) return AVERROR(EIO);
    int written = 0;
    while (written < size) {
        ssize_t n = write(o->fd, buf + written, (size_t)(size - written));
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return n < 0 ? AVERROR(errno) : AVERROR(EIO);
        written += (int)n;
    }
    return written;
}

static int64_t seek_io(void *opaque, int64_t offset, int whence)
{
    struct Output *o = opaque;
    whence &= ~AVSEEK_FORCE;
    if (whence == AVSEEK_SIZE) {
        struct stat st;
        return fstat(o->fd, &st) ? AVERROR(errno) : st.st_size;
    }
    off_t pos = lseek(o->fd, (off_t)offset, whence);
    return pos < 0 ? AVERROR(errno) : pos;
}

static int open_io(struct Output *o)
{
    bool pipe = !strcmp(command.output, "-") || !strcmp(command.output, "pipe:1");
    const char *protocol = avio_find_protocol_name(command.output);
    if (!pipe && (!protocol || strcmp(protocol, "file"))) return AVERROR_PROTOCOL_NOT_FOUND;
    const char *path = file_path(command.output);
    o->fd = pipe ? dup(STDOUT_FILENO) : open(path, O_WRONLY | O_CREAT |
                                              (command.overwrite ? 0 : O_EXCL), 0666);
    if (o->fd < 0) return AVERROR(errno);
    struct stat dst, src;
    if (fstat(o->fd, &dst)) return AVERROR(errno);
    int rc = !strcmp(command.input, "pipe:0") ? fstat(STDIN_FILENO, &src) :
                                                stat(file_path(command.input), &src);
    if (!rc && src.st_dev == dst.st_dev && src.st_ino == dst.st_ino) return AVERROR(EINVAL);
    bool seekable = !pipe && S_ISREG(dst.st_mode);
    if (seekable && command.overwrite && ftruncate(o->fd, 0)) return AVERROR(errno);
    uint8_t *buf = av_malloc(32768);
    if (!buf) return AVERROR(ENOMEM);
    o->ctx->pb = avio_alloc_context(buf, 32768, 1, o, NULL, write_io, seekable ? seek_io : NULL);
    if (!o->ctx->pb) { av_free(buf); return AVERROR(ENOMEM); }
    o->ctx->flags |= AVFMT_FLAG_CUSTOM_IO;
    return 0;
}

bool vm_header(uint64_t output)
{
    struct Output *o = (struct Output *)(uintptr_t)output;
    int rc = inject("header", output) ? AVERROR(EIO) : open_io(o);
    if (rc >= 0) rc = avformat_write_header(o->ctx, NULL);
    if (rc >= 0) {
        avio_flush(o->ctx->pb);
        rc = o->ctx->pb->error;
    }
    if (rc < 0) return failure("write Matroska header", rc);
    event("phase", "header", output, o->ctx->nb_streams);
    return true;
}

bool vm_packet_new(uint64_t *out)
{
    AVPacket *p = inject("packet_new", 0) ? NULL : av_packet_alloc();
    if (!p) return failure("allocate packet", AVERROR(ENOMEM));
    *out = (uintptr_t)p;
    event("acquire", "packet", *out, 0);
    return true;
}

bool vm_read(uint64_t input, uint64_t packet, uint64_t *index, uint64_t *key, uint64_t *why)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    empty("read", p);
    int rc = inject("read", packet) ? AVERROR(EIO) :
             inject("read_again", packet) ? AVERROR(EAGAIN) : av_read_frame(ctx, p);
    if (rc < 0) {
        if (rc == AVERROR_EOF && ctx->pb && ctx->pb->error < 0) rc = ctx->pb->error;
        av_packet_unref(p);
        *why = rc == AVERROR_EOF ? 0 : rc == AVERROR(EAGAIN) ? 1 : 2;
        event("read", *why == 0 ? "eof" : *why == 1 ? "again" : "error", packet, rc);
        return *why == 2 ? failure("read packet", rc) : false;
    }
    *index = (uint64_t)p->stream_index;
    *key = !!(p->flags & AV_PKT_FLAG_KEY);
    event("read", "packet", packet, p->stream_index);
    return true;
}

/* Expose demux clock inputs in microseconds. The checked driver chooses the
   increment and holds the estimate for each selected stream, including drops. */
bool vm_clock_inputs(uint64_t input, uint64_t packet, uint64_t *pts_us, uint64_t *dts_us,
                     uint64_t *lead_us, uint64_t *duration_us, uint64_t *audio_frame_us, uint64_t *field_us)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    const AVPacket *p = (const AVPacket *)(uintptr_t)packet;
    const AVStream *s = ctx->streams[p->stream_index];
    const AVCodecParameters *par = s->codecpar;
    if (inject("clock", packet)) return failure("inspect packet clock", AVERROR(EIO));
    *pts_us = p->pts == AV_NOPTS_VALUE ? (uint64_t)AV_NOPTS_VALUE :
              (uint64_t)av_rescale_q(p->pts, s->time_base, AV_TIME_BASE_Q);
    *dts_us = p->dts == AV_NOPTS_VALUE ? (uint64_t)AV_NOPTS_VALUE :
              (uint64_t)av_rescale_q(p->dts, s->time_base, AV_TIME_BASE_Q);
    *lead_us = s->avg_frame_rate.num ?
               (uint64_t)av_rescale_q_rnd(par->video_delay, av_inv_q(s->avg_frame_rate),
                                           AV_TIME_BASE_Q, AV_ROUND_ZERO) : 0;
    *duration_us = p->duration ? (uint64_t)av_rescale_q(p->duration, s->time_base, AV_TIME_BASE_Q) :
                                 (uint64_t)AV_NOPTS_VALUE;
    *audio_frame_us = par->codec_type == AVMEDIA_TYPE_AUDIO && par->sample_rate > 0 ?
                      (uint64_t)AV_TIME_BASE * par->frame_size / par->sample_rate : (uint64_t)AV_NOPTS_VALUE;
    *field_us = 0;
    if (par->codec_type == AVMEDIA_TYPE_VIDEO && par->framerate.num) {
        const AVCodecDescriptor *desc = avcodec_descriptor_get(par->codec_id);
        const AVCodecParserContext *parser = av_stream_get_parser(s);
        int fields = desc && (desc->props & AV_CODEC_PROP_FIELDS) && parser ? 1 + parser->repeat_pict : 2;
        AVRational tick = av_inv_q(av_mul_q(par->framerate, (AVRational){2, 1}));
        *field_us = (uint64_t)av_rescale_q(fields, tick, AV_TIME_BASE_Q);
    }
    return true;
}

bool vm_set_dts(uint64_t input, uint64_t packet, uint64_t estimated_us)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    if (inject("set_dts", packet)) return failure("apply packet decode timestamp", AVERROR(EIO));
    if (p->dts == AV_NOPTS_VALUE)
        p->dts = av_rescale_q((int64_t)estimated_us, AV_TIME_BASE_Q, ctx->streams[p->stream_index]->time_base);
    return true;
}

bool vm_map(uint64_t input, uint64_t output, uint64_t packet, uint64_t destination,
            uint64_t *pts, uint64_t *dts, uint64_t *nonstrict)
{
    AVFormatContext *in = (AVFormatContext *)(uintptr_t)input;
    struct Output *o = (struct Output *)(uintptr_t)output;
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    if (inject("map", packet)) return failure("map packet", AVERROR(EIO));
    if ((unsigned)p->stream_index >= in->nb_streams || destination >= o->ctx->nb_streams)
        return failure("map packet index", AVERROR_STREAM_NOT_FOUND);
    const AVStream *src = in->streams[p->stream_index], *dst = o->ctx->streams[destination];
    if (dst->codecpar->codec_type == AVMEDIA_TYPE_AUDIO) {
        if (dst->codecpar->sample_rate <= 0 || p->dts == AV_NOPTS_VALUE)
            return failure("rescale audio timestamp", AVERROR_INVALIDDATA);
        /* FFmpeg's stream-copy mux path converts audio relative to its sample
           clock to avoid cumulative rounding with a coarse input time base. */
        int samples = av_get_audio_frame_duration2(dst->codecpar, p->size);
        if (!samples) samples = dst->codecpar->frame_size;
        AVRational sample_time = {1, dst->codecpar->sample_rate};
        p->dts = av_rescale_delta(src->time_base, p->dts, sample_time, samples, &o->audio_delta, dst->time_base);
        p->pts = p->dts;
        p->duration = av_rescale_q(p->duration, src->time_base, dst->time_base);
    } else {
        av_packet_rescale_ts(p, src->time_base, dst->time_base);
    }
    p->time_base = dst->time_base;
    p->stream_index = dst->index;
    p->pos = -1;
    *pts = (uint64_t)p->pts;
    *dts = (uint64_t)p->dts;
    *nonstrict = !!(o->ctx->oformat->flags & AVFMT_TS_NONSTRICT);
    event("map", "packet", packet, dst->index);
    return true;
}

bool vm_drop(uint64_t packet)
{
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    av_packet_unref(p);
    empty("drop", p);
    return !inject("drop", packet) || failure("drop packet", AVERROR(EIO));
}

bool vm_write(uint64_t output, uint64_t packet, uint64_t pts, uint64_t dts)
{
    struct Output *o = (struct Output *)(uintptr_t)output;
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    p->pts = (int64_t)pts;
    p->dts = (int64_t)dts;
#ifdef VIVE_REMUX_TESTS
    if (command.trace)
        fprintf(stderr, "VIVE_REMUX_TS %d %" PRId64 " %" PRId64 " %" PRId64 " %d\n",
                p->stream_index, p->pts, p->dts, p->duration, p->size);
#endif
    /* The fault reaches libavformat's real consuming error path. */
    if (inject("write", packet)) p->stream_index = (int)o->ctx->nb_streams;
    int rc = av_interleaved_write_frame(o->ctx, p);
    empty("write", p);
    if (rc >= 0) rc = o->ctx->pb->error;
    event("write", rc < 0 ? "error" : "ok", packet, rc);
    return rc >= 0 || failure("write packet", rc);
}

bool vm_trailer(uint64_t output)
{
    struct Output *o = (struct Output *)(uintptr_t)output;
    int rc = av_write_trailer(o->ctx);
    avio_flush(o->ctx->pb);
    if (rc >= 0) rc = o->ctx->pb->error;
    if (inject("trailer", output)) rc = AVERROR(EIO);
    event("phase", "trailer", output, rc);
    return rc >= 0 || failure("write Matroska trailer", rc);
}

bool vm_packet_free(uint64_t packet)
{
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    empty("free", p);
    av_packet_free(&p);
    event("release", "packet", packet, 0);
    return !inject("packet_free", packet) || failure("release packet", AVERROR(EIO));
}

bool vm_output_close(uint64_t output)
{
    struct Output *o = (struct Output *)(uintptr_t)output;
    int rc = 0;
    if (o->ctx->pb) {
        rc = o->ctx->pb->error;
        av_freep(&o->ctx->pb->buffer);
        avio_context_free(&o->ctx->pb);
    }
    avformat_free_context(o->ctx);
    if (o->fd >= 0 && close(o->fd) && rc >= 0) rc = AVERROR(errno);
    av_free(o);
    event("release", "output", output, rc);
    if (inject("output_close", output)) rc = AVERROR(EIO);
    return rc >= 0 || failure("close output", rc);
}

bool vm_input_close(uint64_t input)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)input;
    avformat_close_input(&ctx);
    event("release", "input", input, 0);
    return !inject("input_close", input) || failure("close input", AVERROR(EIO));
}

int vm_run_command(const char *input, const char *output, bool overwrite, uint64_t audio_mode, bool copyinkf)
{
    command = (struct Command){.input = !strcmp(input, "-") ? "pipe:0" : input,
                               .output = output, .overwrite = overwrite};
#ifdef VIVE_REMUX_TESTS
    command.failure = getenv("VIVE_REMUX_FAIL");
    command.trace = getenv("VIVE_REMUX_TRACE") != NULL;
#endif
    signal(SIGPIPE, SIG_IGN);
    av_log_set_level(AV_LOG_ERROR);
    uint64_t packets;
    bool ok = vive_remux(audio_mode, copyinkf, &packets);
    if (!ok && !command.reported) fputs("vive-ffmpeg: remux refused the input or requested stream map\n", stderr);
    if (ok) event("done", "packets", 0, (int64_t)packets);
    return ok ? 0 : 1;
}
