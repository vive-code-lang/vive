/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Decode actual PCM packets in two queue generations. The first has no PTS,
 * so FFplay must seed its clock, advance by samples and reset it on seek. */
int ffplay_program_main(int, char **);
#define main ffplay_program_main
#include VIVE_FFPLAY_SOURCE
#undef main
#include <assert.h>

static void send_pcm(PacketQueue *q,AVPacket *p,int64_t pts,int base) {
    assert(av_new_packet(p,8)==0);
    for(int i=0;i<8;i++) p->data[i]=(uint8_t)(base+i);
    p->pts=pts;p->dts=pts;p->duration=4;p->pos=base;
    assert(packet_queue_put(q,p)==0);
}
int main(void) {
    SDL_SetMainReady();assert(SDL_Init(SDL_INIT_TIMER)==0);
    AVCodecContext *codec=avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_PCM_S16LE));
    assert(codec);codec->sample_rate=8000;codec->pkt_timebase=(AVRational){1,1000};
    av_channel_layout_default(&codec->ch_layout,1);
    assert(avcodec_open2(codec,avcodec_find_decoder(AV_CODEC_ID_PCM_S16LE),NULL)==0);
    PacketQueue q={0};Decoder d;SDL_cond *empty=SDL_CreateCond();
    AVPacket *pkt=av_packet_alloc();AVFrame *frame=av_frame_alloc();
    assert(empty && pkt && frame && packet_queue_init(&q)==0 && decoder_init(&d,codec,&q,empty)==0);
    d.start_pts=75;d.start_pts_tb=(AVRational){1,1000};packet_queue_start(&q);
    for(int epoch=0;epoch<2;epoch++) {
        if(epoch) packet_queue_flush(&q);
        send_pcm(&q,pkt,AV_NOPTS_VALUE,epoch+3);
        send_pcm(&q,pkt,AV_NOPTS_VALUE,epoch+6);
        send_pcm(&q,pkt,100,epoch+9);
        assert(packet_queue_put_nullpacket(&q,pkt,0)==0);
        for(int i=0;i<3;i++) {
            assert(decoder_decode_frame(&d,frame,NULL)==1 && frame->nb_samples==4);
            int64_t expected=i==2?800:600+4*i;
            assert(frame->pts==expected && d.next_pts==expected+4);
            printf("%d %d %"PRId64" %d %u\n",epoch,d.pkt_serial,frame->pts,frame->nb_samples,frame->data[0][0]);
            av_frame_unref(frame);
        }
        assert(decoder_decode_frame(&d,frame,NULL)==0 && d.finished==q.serial);
    }
    packet_queue_abort(&q);assert(decoder_decode_frame(&d,frame,NULL)==-1);
    av_frame_free(&frame);av_packet_free(&pkt);decoder_destroy(&d);packet_queue_destroy(&q);
    SDL_DestroyCond(empty);SDL_Quit();return 0;
}
