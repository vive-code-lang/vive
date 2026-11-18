/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include "libavutil/cpu.h"

static AVCodecContext *context(void)
{
    AVCodecContext *c = avcodec_alloc_context3(&ff_libmp3lame_encoder.p);
    c->sample_fmt = AV_SAMPLE_FMT_FLTP;
    c->sample_rate = 44100;
    c->time_base = (AVRational){1,44100};
    c->bit_rate = 128000;
    av_channel_layout_default(&c->ch_layout, 2);
    return c;
}

static void init_failure(int failure)
{
    AVCodecContext *c = context();
    LAMEContext *s = c->priv_data;
    deny_plane = failure <= 2 ? failure : 0;
    plane_number = 0;
    deny_dsp = failure == 3;
    int rc = mp3lame_encode_init(c);
    printf("init %d %d %d %d %d %d %d\n", failure, rc, !!s->samples_flt[0], !!s->samples_flt[1],
           !!s->buffer, !!s->fdsp, !!s->afq.frames);
    deny_plane = deny_dsp = 0;
    avcodec_free_context(&c);
}

static void frame_edge(int kind)
{
    AVCodecContext *c = context();
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = NULL;
    int rc, got = 0;
    if (avcodec_open2(c, &ff_libmp3lame_encoder.p, NULL) < 0) exit(2);
    LAMEContext *s = c->priv_data;
    unsigned header = kind == 0 || kind == 4 ? 0 : kind == 1 ? 0xfffb0000 : 0xfffb9000;
    AV_WB32(s->buffer, header);
    s->buffer_index = kind < 3 ? 4 : kind < 5 ? BUFFER_SIZE+1 : 417;
    if (kind == 3) av_max_alloc(1);
    if (kind == 5) deny_side = 1;
    if (kind == 6) {
        frame = av_frame_alloc();
        frame->format = c->sample_fmt;
        frame->nb_samples = 17;
        av_channel_layout_copy(&frame->ch_layout, &c->ch_layout);
        if (av_frame_get_buffer(frame, 0) < 0) exit(2);
        frame->linesize[0] = 95;
    }
    rc = mp3lame_encode_frame(c,pkt,frame,&got);
    av_max_alloc(INT_MAX);
    deny_side = 0;
    printf("frame %d %d %d %d %d %d %d %d %d\n",kind,rc,got,!!s->buffer,s->buffer_index,s->buffer_size,
           pkt->size,pkt->side_data_elems,s->delay_sent);
    av_frame_free(&frame);
    av_packet_free(&pkt);
    avcodec_free_context(&c);
}

static void scale_edges(int cpu, int rounding)
{
    static const uint32_t bits[] = {0,0x80000000,1,0x80000001,0x7fffff,0x800000,0x3f800000,0xbf800000,
                                    0x7f7fffff,0xff7fffff,0x7f800000,0xff800000,0x7fc12345,0xffc54321,0x7f812345,0xff854321};
    static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    av_force_cpu_flags(cpu);
    AVCodecContext *c = context();
    if (avcodec_open2(c, &ff_libmp3lame_encoder.p, NULL) < 0) exit(2);
    LAMEContext *s = c->priv_data;
    AVFrame *f = av_frame_alloc();
    f->format = c->sample_fmt;
    f->nb_samples = 16;
    av_channel_layout_copy(&f->ch_layout, &c->ch_layout);
    if (av_frame_get_buffer(f,0) < 0) exit(2);
    memcpy(f->data[0], bits, sizeof(bits));
    if (fesetround(modes[rounding])) exit(3);
    feclearexcept(FE_ALL_EXCEPT);
#if CONFIG_LIBVIVE_MPAUDIO
    LameFrame call = {c,s,NULL,f};
    if (!ff_vive_lm_scale((uintptr_t)&call,0,16)) exit(3);
#else
    s->fdsp->vector_fmul_scalar(s->samples_flt[0],(const float *)f->data[0],32768.0f,16);
#endif
    int exceptions = fetestexcept(FE_ALL_EXCEPT);
    printf("scale %d %d %d",cpu,rounding,exceptions);
    for (int i = 0; i < 16; i++) {
        uint32_t value;
        memcpy(&value, &s->samples_flt[0][i], sizeof(value));
        printf(" %08"PRIx32, value);
    }
    putchar('\n');
    fesetround(FE_TONEAREST);
    av_frame_free(&f);
    avcodec_free_context(&c);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (int i=1; i<=3; i++) init_failure(i);
    for (int i=0; i<7; i++) frame_edge(i);
    for (int cpu=-1; cpu<=0; cpu++)
        for (int rounding=0; rounding<4; rounding++) scale_edges(cpu,rounding);
    return 0;
}
