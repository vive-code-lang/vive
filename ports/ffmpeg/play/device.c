#define SDL_MAIN_HANDLED
#include <SDL.h>
#include <signal.h>
#include "device.h"

static volatile sig_atomic_t interrupted;
void play_interrupt(int signal) { (void)signal; interrupted=1; }

bool ffplay_event(uint64_t *event) {
    SDL_Event e;
    *event=0;
    if (interrupted) { *event=1; return true; }
    while (SDL_PollEvent(&e)) {
        if (e.type==SDL_QUIT) { *event=1; break; }
        if (e.type!=SDL_KEYDOWN) continue;
        switch (e.key.keysym.sym) {
        case SDLK_q: case SDLK_ESCAPE: *event=1; break;
        case SDLK_SPACE: case SDLK_p: *event=2; break;
        case SDLK_LEFT: *event=3; break;
        case SDLK_RIGHT: *event=4; break;
        default: continue;
        }
        break;
    }
    return true;
}

bool ffplay_now(uint64_t *micros) {
    uint64_t counter=SDL_GetPerformanceCounter(), freq=SDL_GetPerformanceFrequency();
    *micros=counter/freq*1000000+(counter%freq)*1000000/freq;
    return true;
}

bool ffplay_wait(uint64_t millis) { SDL_Delay((Uint32)millis); return true; }

bool ffplay_read_packet(uint64_t input,uint64_t *ready,uint64_t *bytes,uint64_t *pts) {
    struct PlayInput *p=(void *)(uintptr_t)input;
    p->packet=(struct PlayPacket){0};
    *ready=play_pull_next(&p->pull,&p->packet);
    *bytes=p->packet.bytes;
    *pts=p->packet.pts;
    return true;
}
