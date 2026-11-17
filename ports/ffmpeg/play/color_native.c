#include "color.h"
#include <libavutil/frame.h>
#include <libswscale/swscale.h>
#include <stdlib.h>
#include <string.h>

/* The native fallback retains the previously admitted RGB0 conversion on
 * architectures where the checked implementation lacks native SIMD parity. */
struct PlayColor { AVFrame *input,*rgb; SwsContext *scale; int cw,ch; };
void play_color_close(struct PlayColor *p) {
    if(p) { av_frame_free(&p->input);av_frame_free(&p->rgb);sws_free_context(&p->scale);free(p); }
}
struct PlayColor *play_color_open(int w,int h,int cw,int ch,unsigned range) {
    struct PlayColor *p=calloc(1,sizeof *p);
    if(!p) return NULL;
    p->input=av_frame_alloc();p->rgb=av_frame_alloc();p->scale=sws_alloc_context();p->cw=cw;p->ch=ch;
    if(!p->input || !p->rgb || !p->scale) goto fail;
    p->input->width=p->rgb->width=w;p->input->height=p->rgb->height=h;
    p->input->format=AV_PIX_FMT_YUV420P;p->rgb->format=AV_PIX_FMT_RGB0;
    p->input->color_range=(enum AVColorRange)range;p->input->chroma_location=AVCHROMA_LOC_UNSPECIFIED;
    p->rgb->colorspace=AVCOL_SPC_RGB;p->rgb->color_range=AVCOL_RANGE_JPEG;
    if(av_frame_get_buffer(p->input,0)<0 || av_frame_get_buffer(p->rgb,0)<0) goto fail;
    for(int row=0;row<h;row++) memset(p->rgb->data[0]+row*p->rgb->linesize[0],0,(size_t)w*4);
    return p;
fail:
    play_color_close(p);return NULL;
}
bool play_color_upload(struct PlayColor *p,SDL_Texture *texture,const uint8_t *data,size_t bytes) {
    (void)bytes;
    for(int i=0;i<3;i++) {
        int w=i?p->cw:p->input->width,h=i?p->ch:p->input->height;
        for(int row=0;row<h;row++,data+=w) memcpy(p->input->data[i]+row*p->input->linesize[i],data,(size_t)w);
    }
    if(sws_scale_frame(p->scale,p->rgb,p->input)<0) return false;
    return !SDL_UpdateTexture(texture,NULL,p->rgb->data[0],p->rgb->linesize[0]);
}
