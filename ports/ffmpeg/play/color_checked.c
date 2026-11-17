#include "color.h"
#include "../swscale/planar.h"
#include <stdlib.h>

bool vive_play_video_pixels(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                            uint64_t,uint64_t,uint64_t,uint64_t);
struct PlayColor {
    int w,h,cw,ch;
    unsigned range,arithmetic;
};
struct PlayColor *play_color_open(int w,int h,int cw,int ch,unsigned range) {
    struct PlayColor *p=calloc(1,sizeof *p);
    if(!p) return NULL;
    p->w=w;p->h=h;p->cw=cw;p->ch=ch;p->range=range;
#if defined(__x86_64__)
    /* FFmpeg's direct MMXEXT and SSSE3 kernels round chroma differently. */
    p->arithmetic=__builtin_cpu_supports("ssse3")?VIVE_SWS_X86_SSSE3:VIVE_SWS_X86_MMXEXT;
#else
    p->arithmetic=VIVE_SWS_AARCH64;
#endif
    return p;
}

bool play_color_upload(struct PlayColor *p,SDL_Texture *texture,const uint8_t *frame,size_t bytes) {
    void *pixels; int pitch;
    if (SDL_LockTexture(texture,NULL,&pixels,&pitch)) return false;
    size_t extent=(size_t)(p->h-1)*pitch+4*(size_t)p->w;
    bool ok=vive_play_video_pixels(frame,bytes,pixels,extent,p->w,p->h,p->cw,p->ch,
                                   p->range,p->arithmetic,(unsigned)pitch);
    SDL_UnlockTexture(texture);
    return ok;
}

void play_color_close(struct PlayColor *p) { free(p); }
