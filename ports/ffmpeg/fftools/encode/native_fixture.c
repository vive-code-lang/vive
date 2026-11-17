/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Select the original or registered command encoder translation unit. */
#include ENCODER_SOURCE
#include "stats_fixture.inc"

int encoder_fixture_cli_main(int, char **);

typedef struct SubtitleJob {
    const AVClass *class;
    Scheduler *scheduler;
    OutputStream stream;
    OutputFile file;
    AVSubtitle sub;
    enum AVCodecID id;
    unsigned received;
} SubtitleJob;

static int idle(void *opaque) { return 0; }

static int encode_subtitles(void *opaque)
{
    SubtitleJob *job = opaque;
    AVPacket *packet = av_packet_alloc();
    int code = do_subtitle_out(&job->file, &job->stream, &job->sub, packet);
    av_packet_free(&packet);
    return code;
}

static int receive_subtitles(void *opaque)
{
    SubtitleJob *job = opaque;
    AVPacket *p = av_packet_alloc();
    int code;
    for (;;) {
        code = sch_mux_receive(job->scheduler, 0, p);
        if (code < 0) {
            if (p->stream_index >= 0 && code == AVERROR_EOF) continue;
            break;
        }
        int64_t pts = job->sub.pts;
        if (job->id == AV_CODEC_ID_DVB_SUBTITLE)
            pts += 1000LL * (job->received ? job->sub.end_display_time : job->sub.start_display_time);
        av_assert0(p->pts == pts && p->dts == pts && p->duration == 1000LL * job->sub.end_display_time);
        av_assert0(p->size > 0 && p->time_base.num == 1 && p->time_base.den == AV_TIME_BASE);
        printf("packet %u pts=%"PRId64" duration=%"PRId64" size=%d\n", job->received, p->pts, p->duration, p->size);
        fwrite(p->data, 1, p->size, stdout);
        fputc('\n', stdout);
        job->received++;
        av_packet_unref(p);
    }
    av_packet_free(&p);
    return code;
}

static void subtitle_job(enum AVCodecID codec_id)
{
    const AVCodec *codec = avcodec_find_encoder(codec_id);
    SubtitleJob j = { .id = codec_id };
    AVCodecContext *ctx;
    uint8_t pixels[] = { 0,1,2,3, 3,2,1,0, 1,2,3,0, 0,3,2,1 };
    uint32_t palette[] = { 0, 0xff0000ff, 0xff00ff00, 0xffff0000 };
    char left_line[] = "0,0,Default,,0,0,0,,left";
    char right_line[] = "1,0,Default,,0,0,0,,right";
    AVSubtitleRect left = { .type = SUBTITLE_ASS, .ass = left_line };
    AVSubtitleRect right = { .type = SUBTITLE_ASS, .ass = right_line };
    AVSubtitleRect image = { .type = SUBTITLE_BITMAP, .x = 2, .y = 2, .w = 4, .h = 4,
                             .nb_colors = 4, .data = { pixels, (uint8_t *)palette }, .linesize = {4} };
    AVSubtitleRect *rects[] = { codec_id == AV_CODEC_ID_ASS ? &left : &image, &right };
    int64_t stamp;

    av_assert0(codec);
    j.scheduler = sch_alloc();
    av_assert0(j.scheduler);
    j.stream.file = &j.file;
    j.file.start_time = 500000;
    j.file.recording_time = INT64_MAX;
    j.sub = (AVSubtitle){ .pts = 1100000, .start_display_time = 100, .end_display_time = 600,
                          .num_rects = codec_id == AV_CODEC_ID_ASS ? 2 : 1, .rects = rects };
    av_assert0(sch_add_enc(j.scheduler, encode_subtitles, &j, NULL) == 0);
    av_assert0(sch_add_mux(j.scheduler, receive_subtitles, idle, &j, 0, 1) == 0);
    av_assert0(sch_add_mux_stream(j.scheduler, 0) == 0);
    av_assert0(sch_add_filtergraph(j.scheduler, 0, 1, idle, &j) == 0);
    av_assert0(sch_connect(j.scheduler, SCH_FILTER_OUT(0, 0), SCH_ENC(0)) == 0);
    av_assert0(sch_connect(j.scheduler, SCH_ENC(0), SCH_MSTREAM(0, 0)) == 0);
    av_assert0(sch_mux_stream_ready(j.scheduler, 0, 0) == 0);
    av_assert0(enc_alloc(&j.stream.enc, codec, j.scheduler, 0, NULL) == 0);
    ctx = j.stream.enc->enc_ctx;
    ctx->width = 32;
    ctx->height = 24;
    ctx->time_base = AV_TIME_BASE_Q;
    if (codec_id == AV_CODEC_ID_ASS) {
        ctx->subtitle_header = (uint8_t *)av_strdup("[Script Info]\n");
        ctx->subtitle_header_size = strlen((char *)ctx->subtitle_header);
    }
    av_assert0(avcodec_open2(ctx, codec, NULL) == 0);
    av_assert0(sch_start(j.scheduler) == 0);
    while (!sch_wait(j.scheduler, 10000, &stamp)) {}
    av_assert0(sch_stop(j.scheduler, NULL) == 0);
    av_assert0(j.received == 2 && j.stream.enc->frames_encoded == 2);
    enc_free(&j.stream.enc);
    sch_free(&j.scheduler);
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--ass-fixture")) {
        subtitle_job(AV_CODEC_ID_ASS);
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "--dvb-fixture")) {
        subtitle_job(AV_CODEC_ID_DVB_SUBTITLE);
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "--stats-fixture")) {
        encoder_stats_fixture(0);
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "--vstats-fixture")) {
        encoder_stats_fixture(1);
        return 0;
    }
    return encoder_fixture_cli_main(argc, argv);
}
