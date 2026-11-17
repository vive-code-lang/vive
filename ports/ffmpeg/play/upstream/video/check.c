/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Decode real raw packets against a stopped FFplay clock. Compare the kept
 * frame, its queue handoff and the discarded frames with stock. */
int ffplay_program_main(int, char **);
#define main ffplay_program_main
#include VIVE_FFPLAY_SOURCE
#undef main
#include <assert.h>
#include <fenv.h>

static void packet(PacketQueue *q, AVPacket *p, int64_t pts, uint8_t fill)
{
    assert(av_new_packet(p, 32) == 0);
    memset(p->data, fill, p->size);
    p->pts = p->dts = pts;
    assert(packet_queue_put(q, p) == 0);
}

static void timeline(int id, int policy, int master, int64_t pts, double now,
                     double delay, int same_generation, int successor)
{
    VideoState *s = av_mallocz(sizeof(*s));
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_RAWVIDEO);
    AVCodecContext *ctx = avcodec_alloc_context3(decoder);
    AVFrame *f = av_frame_alloc();
    AVPacket *p = av_packet_alloc();
    assert(s && ctx && f && p);
    s->ic = avformat_alloc_context();
    s->video_st = avformat_new_stream(s->ic, NULL);
    s->video_st->time_base = (AVRational){1, 1000};
    ctx->width = 8;
    ctx->height = 4;
    ctx->pix_fmt = AV_PIX_FMT_GRAY8;
    ctx->pkt_timebase = s->video_st->time_base;
    assert(avcodec_open2(ctx, decoder, NULL) == 0);
    assert(packet_queue_init(&s->videoq) == 0);
    assert(frame_queue_init(&s->pictq, &s->videoq, 3, 1) == 0);
    s->continue_read_thread = SDL_CreateCond();
    assert(s->continue_read_thread && decoder_init(&s->viddec, ctx, &s->videoq, s->continue_read_thread) == 0);
    packet_queue_start(&s->videoq);
    init_clock(&s->vidclk, &s->videoq.serial);
    init_clock(&s->extclk, &s->extclk.serial);
    set_clock_at(&s->vidclk, now, s->videoq.serial - !same_generation, 0);
    set_clock_at(&s->extclk, now, 1, 0);
    s->vidclk.paused = s->extclk.paused = 1;
    s->av_sync_type = master;
    s->frame_last_filter_delay = delay;
    framedrop = policy;
    packet(&s->videoq, p, pts, 13 + id);
    if (successor)
        packet(&s->videoq, p, pts, 71);

    int kept = get_video_frame(s, f);
    printf("%d %d %d %"PRId64" %d\n", id, kept, s->frame_drops_early, f->pts, !!f->buf[0]);
    if (kept) {
        assert(queue_picture(s, f, 1.25, 0.125, 1344, s->viddec.pkt_serial) == 0);
        Frame *q = frame_queue_peek(&s->pictq);
        printf("q %d %d %d %"PRId64" %.3f %.3f %d %u %d\n", q->width, q->height, q->format,
               q->pos, q->pts, q->duration, q->serial, q->frame->data[0][0], !!f->buf[0]);
    }
    decoder_destroy(&s->viddec);
    frame_queue_destroy(&s->pictq);
    packet_queue_destroy(&s->videoq);
    SDL_DestroyCond(s->continue_read_thread);
    avformat_free_context(s->ic);
    av_packet_free(&p);
    av_frame_free(&f);
    av_free(s);
}

static void decisions(void)
{
    const double clocks[] = {NAN, -INFINITY, 1.0, 2.0, 11.0, 11.0001};
    int id = 0;
    for (unsigned time = 0; time < FF_ARRAY_ELEMS(clocks); time++)
        for (int policy = -1; policy <= 1; policy++)
            for (int master = 0; master < 2; master++)
                timeline(id++, policy, master ? AV_SYNC_VIDEO_MASTER : AV_SYNC_EXTERNAL_CLOCK,
                         1000, clocks[time], 0.0, 1, 1);
    timeline(id++, 1, AV_SYNC_EXTERNAL_CLOCK, 1000, 1.0, .25, 1, 1);
    timeline(id++, 1, AV_SYNC_EXTERNAL_CLOCK, 1000, 2.0, 0.0, 0, 1);
    timeline(id++, 1, AV_SYNC_EXTERNAL_CLOCK, 1000, 2.0, 0.0, 1, 0);
    timeline(id++, 1, AV_SYNC_EXTERNAL_CLOCK, AV_NOPTS_VALUE, 2.0, 0.0, 1, 1);
}

int main(void)
{
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    SDL_SetMainReady();
    assert(SDL_Init(SDL_INIT_TIMER) == 0);
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(modes); i++) {
        assert(fesetround(modes[i]) == 0);
        decisions();
    }
    assert(fesetround(FE_TONEAREST) == 0);
    SDL_Quit();
    return 0;
}
