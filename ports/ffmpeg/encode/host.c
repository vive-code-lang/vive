/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "encode.h"
#include "native.h"
#include "../media_io.h"
#ifdef VIVE_PARALLEL_RECODE
#include "../recode/parallel.h"
#endif
#ifdef VIVE_MKV_MUX
#include "../mkv_mux/adapter.h"
#endif

#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/imgutils.h>
#include <libavutil/mem.h>

extern bool vive_range_luma(uint8_t *data, size_t len, uint64_t *written);
extern bool vive_range_chroma(uint8_t *data, size_t len, uint64_t *written);

extern bool vive_encode_mpeg4(uint64_t limit, uint64_t *frames, uint64_t *packets);

struct Command {
    const char *input, *output;
    bool overwrite, xerror, reported;
    int threads;
    struct ViveMediaInput source;
#ifdef VIVE_ENCODE_TESTS
    const char *fail;
    unsigned ordinal;
    bool trace, draining;
#endif
};
static _Thread_local struct Command command;

#ifdef VIVE_PARALLEL_RECODE
static _Thread_local struct ViveMediaInput *decoder_source;

void vp_capture_command(struct VPCommand *job)
{
    *job = (struct VPCommand){
        .input = command.input, .output = command.output,
        .overwrite = command.overwrite, .xerror = command.xerror,
        .threads = command.threads, .source = &command.source,
#ifdef VIVE_ENCODE_TESTS
        .fail = command.fail, .trace = command.trace,
#endif
    };
}

void vp_bind_decoder_command(const struct VPCommand *job)
{
    command = (struct Command){
        .input = job->input, .output = job->output, .threads = job->threads,
        .overwrite = job->overwrite, .xerror = job->xerror,
#ifdef VIVE_ENCODE_TESTS
        .fail = job->fail, .trace = job->trace,
#endif
    };
    decoder_source = job->source;
}

void vp_unbind_decoder_command(void)
{
    decoder_source = NULL;
    command = (struct Command){0};
}
#endif

struct Input {
    AVFormatContext *ctx;
    AVPacket *raw;
    bool full_range;
};

#ifdef VIVE_ENCODE_TESTS
static void event(const char *action, const char *site, uint64_t id, int64_t value)
{
    if (command.trace)
        fprintf(stderr, "VIVE_ENCODE %s %s %" PRIx64 " %" PRId64 "\n", action, site, id, value);
}

static bool inject(const char *site, uint64_t id)
{
    size_t n = strlen(site);
    if (!command.fail || strncmp(command.fail,site,n) || command.fail[n] != ':') return false;
#ifdef VIVE_PARALLEL_RECODE
    unsigned ordinal = vp_fault_ordinal(&command.ordinal);
#else
    unsigned ordinal = ++command.ordinal;
#endif
    if (ordinal != strtoul(command.fail+n+1,NULL,10)) return false;
    event("reject",site,id,ordinal);
    return true;
}

static void frame_state(const char *site, const AVFrame *f)
{
    event(f->data[0] || f->buf[0] || f->nb_extended_buf ? "dirty" : "empty",site,(uintptr_t)f,0);
}

static void packet_state(const char *site, const AVPacket *p)
{
    event(p->data || p->size || p->buf || p->side_data_elems || p->opaque_ref ? "dirty" : "empty",
          site,(uintptr_t)p,0);
}

static void packet_time(const char *site, const AVPacket *p)
{
    if (command.trace)
        fprintf(stderr,"VIVE_ENCODE_TS %s %" PRId64 " %" PRId64 " %" PRId64 " %d %d\n",
                site,p->pts,p->dts,p->duration,p->size,command.draining);
}
#else
#define event(action,site,id,value) ((void)0)
#define inject(site,id) false
#define frame_state(site,frame) ((void)0)
#define packet_state(site,pkt) ((void)0)
#define packet_time(site,pkt) ((void)0)
#endif

static bool failure(const char *site, int rc)
{
    if (!command.reported) {
        char text[AV_ERROR_MAX_STRING_SIZE];
        av_strerror(rc,text,sizeof text);
        fprintf(stderr,"vive-ffmpeg: %s: %s\n",site,text);
        command.reported = true;
    }
    return false;
}

bool ve_recode_error(const char *site, int rc)
{
    return failure(site, rc);
}

static bool status(const char *site, uint64_t id, int rc, uint64_t *why)
{
    if (rc >= 0) { event(site,"ok",id,rc); return true; }
    *why = rc == AVERROR_EOF ? 0 : rc == AVERROR(EAGAIN) ? 1 : 2;
    event(site,*why == 0 ? "eof" : *why == 1 ? "again" : "error",id,rc);
    return *why == 2 ? failure(site,rc) : false;
}

bool ve_input_open(uint64_t *out)
{
    const AVInputFormat *y4m = av_find_input_format("yuv4mpegpipe");
    if (!y4m) return failure("registered YUV4MPEG2 demuxer",AVERROR_DEMUXER_NOT_FOUND);
    struct Input *in = inject("input_open",0) ? NULL : av_mallocz(sizeof *in);
    if (!in) return failure("allocate input",AVERROR(ENOMEM));
    int rc = vive_open_media_input(&in->ctx, &command.source, command.input, y4m);
    if (rc >= 0 && in->ctx->nb_streams != 1) rc = AVERROR_INVALIDDATA;
    if (rc >= 0 && !(in->raw = av_packet_alloc())) rc = AVERROR(ENOMEM);
    if (rc < 0) {
        av_packet_free(&in->raw);
        vive_close_media_input(&in->ctx); av_free(in);
        return failure("open YUV4MPEG2 input",rc);
    }
    const AVCodecParameters *par=in->ctx->streams[0]->codecpar;
    in->full_range=par->color_range == AVCOL_RANGE_JPEG || par->format == AV_PIX_FMT_YUVJ420P;
    *out = (uintptr_t)in;
    event("acquire","input",*out,0);
    return true;
}

bool ve_input_info(uint64_t input, uint64_t *width, uint64_t *height, uint64_t *is420,
                   uint64_t *progressive, uint64_t *fps_num, uint64_t *fps_den)
{
    const struct Input *in = (struct Input *)(uintptr_t)input;
    const AVStream *s = in->ctx->streams[0];
    if (inject("input_info",input)) return failure("read YUV4MPEG2 profile",AVERROR(EIO));
    *width = s->codecpar->width; *height = s->codecpar->height;
    *is420 = s->codecpar->format == AV_PIX_FMT_YUV420P || s->codecpar->format == AV_PIX_FMT_YUVJ420P;
    *progressive = s->codecpar->field_order == AV_FIELD_PROGRESSIVE;
    *fps_num = s->avg_frame_rate.num; *fps_den = s->avg_frame_rate.den;
    return true;
}

bool ve_open_encoder_stream(const AVStream *s, AVRational time_base,
                            enum AVChromaLocation chroma, uint64_t *out)
{
    const AVCodecParameters *par = s->codecpar;
    const AVCodec *codec = avcodec_find_encoder_by_name("mpeg4");
    const AVOutputFormat *format = av_guess_format("matroska",NULL,NULL);
    if (!codec || !format) return failure("registered MPEG-4 encoder or Matroska muxer",AVERROR(ENOENT));
    AVCodecContext *e = inject("encoder_open",0) ? NULL : avcodec_alloc_context3(codec);
    if (!e) return failure("allocate MPEG-4 encoder",AVERROR(ENOMEM));
    e->width = par->width; e->height = par->height; e->pix_fmt = AV_PIX_FMT_YUV420P;
    e->time_base = time_base; e->framerate = s->avg_frame_rate;
    e->sample_aspect_ratio = s->sample_aspect_ratio;
    e->color_range = AVCOL_RANGE_MPEG;
    e->colorspace = par->color_space;
    e->color_primaries = par->color_primaries; e->color_trc = par->color_trc;
    e->chroma_sample_location = chroma;
    e->field_order = AV_FIELD_PROGRESSIVE;
    e->max_b_frames = 2; e->gop_size = 12; e->thread_count = command.threads;
    e->flags |= AV_CODEC_FLAG_QSCALE | AV_CODEC_FLAG_FRAME_DURATION;
    e->global_quality = 3 * FF_QP2LAMBDA;
    if (format->flags & AVFMT_GLOBALHEADER) e->flags |= AV_CODEC_FLAG_GLOBAL_HEADER;
    int rc = avcodec_open2(e,codec,NULL);
    if (rc < 0) { avcodec_free_context(&e); return failure("open MPEG-4 encoder",rc); }
    *out = (uintptr_t)e; event("acquire","encoder",*out,0);
    return true;
}

bool ve_encoder_open(uint64_t input, uint64_t *out)
{
    const struct Input *in = (struct Input *)(uintptr_t)input;
    const AVStream *s = in->ctx->streams[0];
    return ve_open_encoder_stream(s, s->time_base,
                                  in->full_range ? AVCHROMA_LOC_UNSPECIFIED : s->codecpar->chroma_location, out);
}

bool ve_open_format_input(AVFormatContext **ctx, const AVInputFormat *format)
{
    struct ViveMediaInput *source = &command.source;
#ifdef VIVE_PARALLEL_RECODE
    if (decoder_source) source = decoder_source;
#endif
    int rc = inject("input_open",0) ? AVERROR(EIO) :
             vive_open_media_input(ctx, source, command.input, format);
    if (rc < 0) return failure("open input",rc);
    event("acquire","input",(uintptr_t)*ctx,0);
    return true;
}

bool ve_close_format_input(AVFormatContext *ctx)
{
    uint64_t id = (uintptr_t)ctx;
    vive_close_media_input(&ctx);
    event("release","input",id,0);
    return !inject("input_close",id) || failure("close input",AVERROR(EIO));
}

bool ve_output_new(uint64_t *out)
{
    AVFormatContext *o = NULL;
    int rc = inject("output_new",0) ? AVERROR(EIO) :
             avformat_alloc_output_context2(&o,NULL,"matroska",command.output);
    if (rc < 0) return failure("allocate Matroska output",rc);
    *out = (uintptr_t)o; event("acquire","output",*out,0);
    return true;
}

/* FFmpeg duplicates the admitted descriptor. A pipe remains nonseekable even
   when stdout points to a regular file, just as in the stock command. */
static int open_output_io(AVFormatContext *o)
{
    int fd = vive_open_media_output(command.input,command.output,command.overwrite,&command.source);
    if (fd < 0) return AVERROR(errno);

    bool pipe = vive_media_stdout(command.output);
    AVDictionary *opts = NULL;
    int rc = av_dict_set_int(&opts,"fd",fd,0);
    if (rc >= 0) rc = avio_open2(&o->pb,pipe ? "pipe:1" : "fd:",AVIO_FLAG_WRITE,NULL,&opts);
    av_dict_free(&opts);
    if (close(fd) && rc >= 0) rc=AVERROR(errno);
    return rc;
}

bool ve_header(uint64_t encoder, uint64_t output)
{
    AVCodecContext *e = (AVCodecContext *)(uintptr_t)encoder;
    AVFormatContext *o = (AVFormatContext *)(uintptr_t)output;
    if (inject("header",output)) return failure("write Matroska header",AVERROR(EIO));
    AVStream *s = avformat_new_stream(o,NULL);
    if (!s) return failure("allocate output stream",AVERROR(ENOMEM));
    s->time_base = e->time_base; s->avg_frame_rate = e->framerate; s->sample_aspect_ratio = e->sample_aspect_ratio;
    int rc = avcodec_parameters_from_context(s->codecpar,e);
    if (rc >= 0) rc = av_dict_set(&s->metadata,"encoder",LIBAVCODEC_IDENT " mpeg4",0);
#ifdef VIVE_PARALLEL_RECODE
    if (rc >= 0) rc = vp_add_audio_stream(o);
#endif
    if (rc >= 0) rc = open_output_io(o);
    if (rc >= 0) {
#ifdef VIVE_MKV_MUX
        if (o->nb_streams == 2) rc = vive_mkv_sink_open(o);
        else
#endif
            rc = avformat_write_header(o,NULL);
    }
    if (rc >= 0) { avio_flush(o->pb); rc = o->pb->error; }
    if (rc < 0) return failure("write Matroska header",rc);
    event("phase","header",output,0); return true;
}

bool ve_frame_new(uint64_t *out)
{
    AVFrame *f = inject("frame_new",0) ? NULL : av_frame_alloc();
    if (!f) return failure("allocate frame",AVERROR(ENOMEM));
    *out = (uintptr_t)f; event("acquire","frame",*out,0); return true;
}

bool ve_packet_new(uint64_t *out)
{
    AVPacket *p = inject("packet_new",0) ? NULL : av_packet_alloc();
    if (!p) return failure("allocate packet",AVERROR(ENOMEM));
    *out = (uintptr_t)p; event("acquire","packet",*out,0); return true;
}

bool ve_read(uint64_t input, uint64_t frame, uint64_t *why)
{
    struct Input *in = (struct Input *)(uintptr_t)input;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVStream *s = in->ctx->streams[0];
    AVPacket *p = in->raw;
    frame_state("read",f);
    int rc = inject("read",frame) ? AVERROR(EIO) :
             inject("read_again",frame) ? AVERROR(EAGAIN) : av_read_frame(in->ctx,p);
    if (rc < 0 && in->ctx->pb->error < 0 && in->ctx->pb->error != AVERROR_EOF) rc = in->ctx->pb->error;
    if (rc == AVERROR_INVALIDDATA && !command.xerror) {
        fprintf(stderr,"vive-ffmpeg: YUV4MPEG2: invalid frame marker; finishing preceding frames\n");
        rc=AVERROR_EOF;
    }
    if (rc >= 0 && in->full_range) rc=av_packet_make_writable(p);
    if (rc >= 0) {
        f->width=s->codecpar->width; f->height=s->codecpar->height; f->format=AV_PIX_FMT_YUV420P;
        rc = av_image_fill_arrays(f->data,f->linesize,p->data,f->format,f->width,f->height,1);
        if (rc >= 0 && (rc != p->size || !p->buf || (p->flags & AV_PKT_FLAG_CORRUPT))) rc = AVERROR_INVALIDDATA;
    }
    if (rc >= 0 && in->full_range) {
        /* Tight Y4M planes share one packed packet. Both chroma components
           use the same checked byte map and may be transformed in one span. */
        size_t luma=(size_t)(f->data[1]-f->data[0]);
        size_t chroma=(size_t)p->size-luma;
        uint64_t written;
        if (!vive_range_luma(f->data[0],luma,&written) || written!=luma ||
            !vive_range_chroma(f->data[1],chroma,&written) || written!=chroma) rc=AVERROR_INVALIDDATA;
    }
    if (rc >= 0) {
        /* The registered demuxer already owns the tightly packed image. */
        f->buf[0] = p->buf; p->buf = NULL;
        f->pts=p->pts; f->duration=p->duration; f->time_base=s->time_base;
        f->sample_aspect_ratio=s->sample_aspect_ratio;
        f->color_range=AVCOL_RANGE_MPEG;
        f->color_primaries=s->codecpar->color_primaries; f->color_trc=s->codecpar->color_trc;
        f->colorspace=s->codecpar->color_space;
        f->chroma_location=in->full_range ? AVCHROMA_LOC_UNSPECIFIED : s->codecpar->chroma_location;
    }
    if (rc>=0) event("read","frame",frame,f->pts);
    else av_frame_unref(f);
    av_packet_unref(p);
    return status("read",frame,rc,why);
}

bool ve_send(uint64_t encoder, uint64_t frame, uint64_t *why)
{
    AVCodecContext *e = (AVCodecContext *)(uintptr_t)encoder;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->quality = e->global_quality;
    int rc = inject("send",frame) ? AVERROR(EIO) :
             inject("send_again",frame) ? AVERROR(EAGAIN) : avcodec_send_frame(e,f);
#ifdef VIVE_ENCODE_TESTS
    if (command.trace)
        fprintf(stderr,"VIVE_ENCODE_SEND %" PRIx64 " %" PRIxPTR " %" PRId64 " %d\n",
                frame,(uintptr_t)f->data[0],f->pts,rc);
#endif
    return status("send",frame,rc,why);
}

bool ve_flush(uint64_t encoder, uint64_t *why)
{
    AVCodecContext *e = (AVCodecContext *)(uintptr_t)encoder;
    int rc = inject("flush",encoder) ? AVERROR(EIO) :
             inject("flush_again",encoder) ? AVERROR(EAGAIN) : avcodec_send_frame(e,NULL);
#ifdef VIVE_ENCODE_TESTS
    if (rc >= 0) command.draining = true;
#endif
    return status("flush",encoder,rc,why);
}

bool ve_receive(uint64_t encoder, uint64_t packet, uint64_t *why)
{
    AVCodecContext *e = (AVCodecContext *)(uintptr_t)encoder;
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    packet_state("receive",p);
    int rc = inject("receive",packet) ? AVERROR(EIO) :
             inject("receive_again",packet) ? AVERROR(EAGAIN) : avcodec_receive_packet(e,p);
    if (rc >= 0) { p->time_base=e->time_base; packet_time("receive",p); }
    else av_packet_unref(p);
    return status("receive",packet,rc,why);
}

bool ve_frame_unref(uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_unref(f); frame_state("unref",f);
    return !inject("frame_unref",frame) || failure("release frame reference",AVERROR(EIO));
}

bool ve_packet_unref(uint64_t packet)
{
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    av_packet_unref(p); packet_state("unref",p);
    return !inject("packet_unref",packet) || failure("release packet reference",AVERROR(EIO));
}

static bool write_packet(uint64_t output, uint64_t packet, unsigned index)
{
    AVFormatContext *o = (AVFormatContext *)(uintptr_t)output;
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    AVStream *s=o->streams[index];
    av_packet_rescale_ts(p,p->time_base,s->time_base);
    p->time_base=s->time_base; p->stream_index=s->index; p->pos=-1;
    packet_time("write",p);
#if defined(VIVE_PARALLEL_RECODE) && defined(VIVE_RECODE_TESTS)
    vp_trace_mux(p);
#endif
    if (inject("write",packet)) p->stream_index=(int)o->nb_streams;
    int rc;
#ifdef VIVE_MKV_MUX
    if (o->opaque) rc=vive_mkv_sink_packet(o,p);
    else
#endif
        rc=av_interleaved_write_frame(o,p);
    packet_state("write",p);
    if (rc>=0) rc=o->pb->error;
    event("write",rc<0 ? "error" : "ok",packet,rc);
    return rc>=0 || failure("write encoded packet",rc);
}

bool ve_write(uint64_t output, uint64_t packet)
{
    return write_packet(output, packet, 0);
}

#ifdef VIVE_PARALLEL_RECODE
bool ve_write_audio(uint64_t output, uint64_t packet)
{
    return write_packet(output, packet, 1);
}
#endif

bool ve_trailer(uint64_t output)
{
    AVFormatContext *o = (AVFormatContext *)(uintptr_t)output;
    int rc;
#ifdef VIVE_MKV_MUX
    if (o->opaque) rc=vive_mkv_sink_trailer(o);
    else
#endif
        rc=av_write_trailer(o);
    avio_flush(o->pb);
    if (rc>=0) rc=o->pb->error;
    if (inject("trailer",output)) rc=AVERROR(EIO);
    event("phase","trailer",output,rc);
    return rc>=0 || failure("write Matroska trailer",rc);
}

bool ve_frame_free(uint64_t frame)
{
    AVFrame *f=(AVFrame *)(uintptr_t)frame; frame_state("free_frame",f); av_frame_free(&f);
    event("release","frame",frame,0);
    return !inject("frame_free",frame) || failure("free frame",AVERROR(EIO));
}

bool ve_packet_free(uint64_t packet)
{
    AVPacket *p=(AVPacket *)(uintptr_t)packet; packet_state("free_packet",p); av_packet_free(&p);
    event("release","packet",packet,0);
    return !inject("packet_free",packet) || failure("free packet",AVERROR(EIO));
}

bool ve_output_close(uint64_t output)
{
    AVFormatContext *o=(AVFormatContext *)(uintptr_t)output;
#ifdef VIVE_MKV_MUX
    vive_mkv_sink_close(o);
#endif
    int rc=o->pb ? avio_closep(&o->pb) : 0;
    avformat_free_context(o); event("release","output",output,rc);
    if (inject("output_close",output)) rc=AVERROR(EIO);
    return rc>=0 || failure("close Matroska output",rc);
}

bool ve_encoder_close(uint64_t encoder)
{
    AVCodecContext *e=(AVCodecContext *)(uintptr_t)encoder;
    avcodec_free_context(&e); event("release","encoder",encoder,0);
    return !inject("encoder_close",encoder) || failure("close MPEG-4 encoder",AVERROR(EIO));
}

bool ve_input_close(uint64_t input)
{
    struct Input *in=(struct Input *)(uintptr_t)input;
    av_packet_free(&in->raw); vive_close_media_input(&in->ctx); av_free(in);
    event("release","input",input,0);
    return !inject("input_close",input) || failure("close YUV4MPEG2 input",AVERROR(EIO));
}

int ve_run_job(const char *input, const char *output, bool overwrite, bool xerror, int threads,
               uint64_t limit, VeJob *job, const char *refusal)
{
    command=(struct Command){.input=!strcmp(input,"-") ? "pipe:0" : input,.output=output,
                             .overwrite=overwrite,.xerror=xerror,.threads=threads};
#ifdef VIVE_ENCODE_TESTS
    command.trace=getenv("VIVE_ENCODE_TRACE")!=NULL; command.fail=getenv("VIVE_ENCODE_FAIL");
#endif
    signal(SIGPIPE,SIG_IGN); av_log_set_level(AV_LOG_ERROR);
    uint64_t frames,packets;
    bool ok=job(limit,&frames,&packets);
    if (ok) { event("done","frames",0,(int64_t)frames); event("done","packets",0,(int64_t)packets); }
    else if (!command.reported) fprintf(stderr,"vive-ffmpeg: %s\n",refusal);
    command = (struct Command){0};
    return ok ? 0 : 1;
}

int ve_run_command(const char *input, const char *output, bool overwrite, bool xerror, int threads, uint64_t limit)
{
    return ve_run_job(input, output, overwrite, xerror, threads, limit, vive_encode_mpeg4,
                      "invalid YUV4MPEG2 profile or MPEG-4 encoder state");
}
