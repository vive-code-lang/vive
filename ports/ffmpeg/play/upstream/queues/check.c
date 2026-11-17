/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile against the selected real FFplay translation unit so its static
 * queues carry real AVPackets, AVFrames, SDL conditions and AVBuffer refs. */
int ffplay_program_main(int, char **);
#define main ffplay_program_main
#include VIVE_FFPLAY_SOURCE
#undef main
#include <assert.h>
struct WaitPacket { PacketQueue *queue; AVPacket *packet; SDL_sem *entered; int serial; };
static int wait_packet(void *arg) {
    struct WaitPacket *w=arg;
    SDL_SemPost(w->entered);
    return packet_queue_get(w->queue,w->packet,1,&w->serial);
}
int main(void) {
    SDL_SetMainReady();
    assert(SDL_Init(SDL_INIT_TIMER)==0);
    PacketQueue q={0};
    AVPacket *input=av_packet_alloc(),*output=av_packet_alloc();
    assert(input && output && packet_queue_init(&q)==0);
    int seq=-7;
    assert(packet_queue_get(&q,output,0,&seq)==-1 && seq==-7);
    assert(av_new_packet(input,4)==0);
    AVBufferRef *ref=av_buffer_ref(input->buf);
    assert(packet_queue_put(&q,input)==-1 && !input->buf && av_buffer_get_ref_count(ref)==1);
    packet_queue_start(&q);
    assert(q.serial==1 && packet_queue_get(&q,output,0,&seq)==0 && seq==-7);
    input->buf=av_buffer_ref(ref);input->data=input->buf->data;input->size=4;input->duration=17;
    assert(packet_queue_put(&q,input)==0 && !input->buf);
    assert(packet_queue_put_nullpacket(&q,input,8)==0);
    assert(q.nb_packets==2 && q.size==(int)(2*sizeof(MyAVPacketList)+4) && q.duration==17);
    assert(packet_queue_get(&q,output,0,&seq)==1 && seq==1 && output->buf && output->duration==17);
    av_packet_unref(output);
    assert(av_buffer_get_ref_count(ref)==1);
    assert(packet_queue_get(&q,output,0,NULL)==1 && !output->data && output->stream_index==8);
    av_packet_unref(output);
    assert(packet_queue_put_nullpacket(&q,input,5)==0);
    packet_queue_flush(&q);
    assert(q.serial==2 && q.size==0 && q.nb_packets==0 && q.duration==0);

    for(int keep=0;keep<=1;keep++) {
        FrameQueue f={0}; assert(frame_queue_init(&f,&q,3,keep)==0);
        assert(frame_queue_last_pos(&f)==-1 && frame_queue_nb_remaining(&f)==0);
        for(int i=0;i<9;i++) {
            Frame *w=frame_queue_peek_writable(&f);w->pos=40+i;w->serial=q.serial;
            w->frame->buf[0]=av_buffer_ref(ref);frame_queue_push(&f);
            assert(frame_queue_peek_readable(&f)->pos==40+i);
            assert(frame_queue_nb_remaining(&f)==1);
            frame_queue_next(&f);
            assert(frame_queue_nb_remaining(&f)==0);
            assert(frame_queue_last_pos(&f)==(keep?40+i:-1));
            assert(av_buffer_get_ref_count(ref)==1+keep);
        }
        if(keep) { packet_queue_flush(&q); assert(frame_queue_last_pos(&f)==-1); }
        frame_queue_destroy(&f);
        assert(av_buffer_get_ref_count(ref)==1);
    }
    struct WaitPacket wait={.queue=&q,.packet=output,.entered=SDL_CreateSemaphore(0),.serial=-99};
    SDL_Thread *blocked=SDL_CreateThread(wait_packet,"wait",&wait);
    assert(blocked && SDL_SemWait(wait.entered)==0);
    packet_queue_abort(&q);
    int rc=0;SDL_WaitThread(blocked,&rc);
    assert(rc==-1 && wait.serial==-99);
    SDL_DestroySemaphore(wait.entered);packet_queue_destroy(&q);
    av_buffer_unref(&ref);av_packet_free(&input);av_packet_free(&output);SDL_Quit();
    puts("packet transfer, EOF packets, flush, generations, frame wrap, retained display and blocked abort");
    return 0;
}
