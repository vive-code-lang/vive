#include "color.h"
#include "../swscale/planar.h"
#include <stdlib.h>

enum { MATRIX_UNSPECIFIED=2, CHROMA_UNSPECIFIED=0 };

struct PlayColor {
    int w,h,cw;
    unsigned range;
    size_t ybytes,cbytes,rgbbytes;
    uint8_t *rgb;
};
struct PlayColor *play_color_open(int w,int h,int cw,int ch,unsigned range) {
    struct PlayColor *p=calloc(1,sizeof *p);
    if(!p) return NULL;
    p->w=w;p->h=h;p->cw=cw;p->range=range;
    p->ybytes=(size_t)w*h;p->cbytes=(size_t)cw*ch;p->rgbbytes=4*p->ybytes;
    /* Match the initialized RGB0 destination on an odd-width direct path,
     * where the pinned scalar converter leaves the last pixel untouched. */
    p->rgb=calloc(1,p->rgbbytes);
    if(!p->rgb) { free(p);return NULL; }
    return p;
}

bool play_color_frame(struct PlayColor *p,const uint8_t *y,const uint8_t **rgb,int *pitch) {
    const uint8_t *u=y+p->ybytes,*v=u+p->cbytes;
    uint64_t written;
    /* ffplay's automatic scale has unspecified matrix and chroma location,
     * independent of the input header's valid C420jpeg/C420mpeg2 siting. */
    if(!vive_sws_planar_rgb(y,p->ybytes,u,p->cbytes,v,p->cbytes,p->rgb,p->rgbbytes,
               VIVE_SWS_YUV420P,VIVE_SWS_RGB0,MATRIX_UNSPECIFIED,p->range,CHROMA_UNSPECIFIED,VIVE_SWS_AARCH64,
               p->w,p->h,p->w,p->cw,p->cw,4*p->w,&written) || written!=p->rgbbytes) return false;
    *rgb=p->rgb;*pitch=4*p->w;
    return true;
}
void play_color_close(struct PlayColor *p) {
    if(p) { free(p->rgb);free(p); }
}
