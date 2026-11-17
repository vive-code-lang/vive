/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise FFmpeg's real output objects, including failures after a trailer
 * callback and a separately failing I/O close. */
#include FFTOOLS_FIXTURE_UNIT
#include "libavutil/avassert.h"
#include "libavformat/mux.h"

static int forced_trailer, released, diagnostics;

static int trailer_result(AVFormatContext *s)
{
    return forced_trailer;
}

static void log_message(void *ctx, int level, const char *fmt, va_list va)
{
    char text[512];
    vsnprintf(text, sizeof(text), fmt, va);
    if (strstr(text, "Error writing trailer:")) diagnostics |= 1;
    if (strstr(text, "Error closing file:"))   diagnostics |= 2;
    if (strstr(text, "Empty output stream"))   diagnostics |= 4;
    if (strstr(text, "Output file is empty"))  diagnostics |= level == AV_LOG_FATAL ? 8 : 16;
    if (strstr(text, "check -ss /"))           diagnostics |= 32;
}

static void freed_packet(void *opaque, uint8_t *data)
{
    released++;
    av_free(data);
}

static AVPacket *counted_packet(void)
{
    AVPacket *p = av_packet_alloc();
    av_assert0(p);
    p->buf = av_buffer_create(av_malloc(1), 1, freed_packet, NULL, 0);
    av_assert0(p->buf);
    return p;
}

static void trailer_case(int trailer, int io, int abort_flags, int packets, int pass, int owned_io)
{
    Muxer *mux = av_mallocz(sizeof(*mux));
    MuxStream *ms = av_mallocz(sizeof(*ms));
    OutputFile *of = &mux->of;
    const AVCodec *pcm = avcodec_find_encoder(AV_CODEC_ID_PCM_S16LE);
    av_assert0(mux && ms && pcm && !avformat_alloc_output_context2(&mux->fc, NULL, "null", "fixture"));
    FFOutputFormat format = *ffofmt(mux->fc->oformat);
    format.write_trailer = trailer_result;
    if (owned_io)
        format.p.flags &= ~AVFMT_NOFILE;
    mux->fc->oformat = &format.p;
    of->url = "fixture";
    of->streams = av_calloc(2, sizeof(*of->streams));
    of->streams[0] = &ms->ost;
    of->nb_streams = 1;
    ms->ost.st = avformat_new_stream(mux->fc, NULL);
    av_assert0(ms->ost.st);
    AVCodecParameters *par = ms->ost.st->codecpar;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_id = AV_CODEC_ID_PCM_S16LE;
    par->sample_rate = 8000;
    av_channel_layout_default(&par->ch_layout, 1);
    ms->ost.st->time_base = (AVRational){1, 8000};
    if (pass >= 0) {
        av_assert0(!enc_alloc(&ms->ost.enc, pcm, NULL, 0, NULL));
        ms->ost.enc->enc_ctx->flags = pass;
    }
    if (owned_io)
        av_assert0(!avio_open(&mux->fc->pb, "/dev/null", AVIO_FLAG_WRITE));
    av_assert0(!mux_check_init(mux));
    if (owned_io)
        mux->fc->pb->error = io;
    ms->ost.packets_written = packets;
    abort_on_flags = abort_flags;
    forced_trailer = trailer;
    diagnostics = 0;
    int result = of_write_trailer(of);
    av_assert0(!mux->fc->pb);
    printf("trailer %d %d %d %d %d %d -> %d diagnostics %d\n",
           trailer, io, abort_flags, packets, pass, owned_io, result, diagnostics);

    ms->pkt = counted_packet();
    ms->bsf_pkt = counted_packet();
    mux->sq_pkt = counted_packet();
    ms->stats.nb_components = 1;
    ms->stats.components = av_calloc(1, sizeof(*ms->stats.components));
    ms->stats.components[0].str = av_strdup("packet");
    av_assert0(!pthread_mutex_init(&ms->stats.lock, NULL));
    ms->stats.lock_initialized = 1;
    /* Clean up a stream array whose second stream never finished opening. */
    of->nb_streams = 2;
    released = 0;
    of_free(&of);
    av_assert0(released == 3 && !of);
    of_free(&of);
}

static void stream_case(AVRational requested, int filter, int no_memory)
{
    Muxer mux = {0};
    MuxStream ms = {0};
    AVCodecContext *enc = avcodec_alloc_context3(NULL);
    av_assert0(enc && !avformat_alloc_output_context2(&mux.fc, NULL, "null", NULL));
    ms.ost.st = avformat_new_stream(mux.fc, NULL);
    ms.par_in = avcodec_parameters_alloc();
    ms.sch_idx = -1;
    ms.ost.st->time_base = requested;
    ms.stream_duration = 2;
    ms.stream_duration_tb = (AVRational){1, 7};
    enc->codec_type = AVMEDIA_TYPE_VIDEO;
    enc->codec_id = AV_CODEC_ID_MPEG4;
    enc->time_base = (AVRational){6, 300};
    enc->framerate = (AVRational){50, 1};
    enc->sample_aspect_ratio = (AVRational){4, 3};
    enc->extradata_size = 3;
    enc->extradata = av_mallocz(3 + AV_INPUT_BUFFER_PADDING_SIZE);
    if (filter)
        av_assert0(!av_bsf_alloc(av_bsf_get_by_name("null"), &ms.bsf_ctx));
    if (no_memory)
        av_max_alloc(1);
    int result = of_stream_init(&mux.of, &ms.ost, enc);
    av_max_alloc(INT_MAX);
    av_assert0(no_memory ? result == AVERROR(ENOMEM) : result == 0);
    printf("init %d/%d filter %d -> %d tb %d/%d duration %"PRId64" packet %d extra %d\n",
           requested.num, requested.den, filter, result, ms.ost.st->time_base.num,
           ms.ost.st->time_base.den, ms.ost.st->duration, !!ms.bsf_pkt,
           ms.ost.st->codecpar->extradata_size);
    av_packet_free(&ms.bsf_pkt);
    av_bsf_free(&ms.bsf_ctx);
    avcodec_parameters_free(&ms.par_in);
    avcodec_free_context(&enc);
    avformat_free_context(mux.fc);
}

int main(void)
{
    av_log_set_callback(log_message);
    trailer_case(AVERROR_EOF, AVERROR(ENOSPC), 3, 0, 0, 1);
    trailer_case(AVERROR(EIO), AVERROR(ENOSPC), 3, 0, 0, 1);
    trailer_case(AVERROR_EOF, 0, 3, 0, AV_CODEC_FLAG_PASS1, 1);
    trailer_case(0, 0, 0, 0, AV_CODEC_FLAG_PASS1 | AV_CODEC_FLAG_PASS2, 0);
    trailer_case(0, 0, 3, 1, -1, 1);
    trailer_case(0, 0, 0, 0, -1, 0);
    stream_case((AVRational){0, 1}, 1, 0);
    stream_case((AVRational){3, 90000}, 0, 0);
    stream_case((AVRational){1, -3}, 0, 0);
    stream_case((AVRational){1, 50}, 1, 1);
    nb_output_files = 2;
    av_max_alloc(1);
    av_assert0(print_sdp(NULL) == AVERROR(ENOMEM));
    return 0;
}
