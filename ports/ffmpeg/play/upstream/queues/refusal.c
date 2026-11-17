/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Count the real FFmpeg/SDL objects acquired before each constructor refusal. */
#include <assert.h>
#include <SDL.h>
#include "libavcodec/avcodec.h"
#include "libavutil/fifo.h"
static unsigned attempt,denied,live;
static int refuse(void) { return ++attempt==denied; }
static AVFifo *test_fifo(size_t n,size_t size,unsigned flags) {
    AVFifo *p=refuse()?NULL:av_fifo_alloc2(n,size,flags);if(p)live++;return p;
}
static SDL_mutex *test_mutex(void) { SDL_mutex *p=refuse()?NULL:SDL_CreateMutex();if(p)live++;return p; }
static SDL_cond *test_cond(void) { SDL_cond *p=refuse()?NULL:SDL_CreateCond();if(p)live++;return p; }
static AVFrame *test_frame(void) { AVFrame *p=refuse()?NULL:av_frame_alloc();if(p)live++;return p; }
static void free_fifo(AVFifo **p) { if(*p)live--;av_fifo_freep2(p); }
static void free_mutex(SDL_mutex *p) { if(p)live--;SDL_DestroyMutex(p); }
static void free_cond(SDL_cond *p) { if(p)live--;SDL_DestroyCond(p); }
static void free_frame(AVFrame **p) { if(*p)live--;av_frame_free(p); }
#define av_fifo_alloc2 test_fifo
#define SDL_CreateMutex test_mutex
#define SDL_CreateCond test_cond
#define av_frame_alloc test_frame
#define av_fifo_freep2 free_fifo
#define SDL_DestroyMutex free_mutex
#define SDL_DestroyCond free_cond
#define av_frame_free free_frame
int ffplay_program_main(int, char **);
#define main ffplay_program_main
#include VIVE_FFPLAY_SOURCE
#undef main
int main(void) {
    SDL_SetMainReady();assert(SDL_Init(SDL_INIT_TIMER)==0);
    PacketQueue q={0};
    packet_queue_destroy(&q);
    for(denied=1;denied<=3;denied++) {
        attempt=0;
        assert(packet_queue_init(&q)==AVERROR(ENOMEM) && !q.pkt_list && !q.mutex && !q.cond && !live);
        packet_queue_destroy(&q);
    }
    FrameQueue f={0};
    frame_queue_destroy(&f);
    for(denied=1;denied<=5;denied++) {
        attempt=0;
        assert(frame_queue_init(&f,&q,3,1)==AVERROR(ENOMEM) && !f.mutex && !f.cond && !f.max_size && !live);
        frame_queue_destroy(&f);
    }
    SDL_Quit();
    puts("2 empty destroys and 8 constructor denials released every acquired object");
    return 0;
}
