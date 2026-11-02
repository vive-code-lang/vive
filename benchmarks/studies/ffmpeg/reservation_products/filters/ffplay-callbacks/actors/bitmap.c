/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive actual video_image_display and video_refresh with native owned frames, queues and textures. */
#include "config.h"
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/intfloat.h"
int subtitle_program(int,char **);
#define av_gettime_relative subtitle_now
#define main subtitle_program
#include SUBTITLE_FFPLAY
#undef main
#undef av_gettime_relative

int64_t subtitle_now(void) { return 1000000; }

enum { W=48,H=32,PIC_W=16,PIC_H=12 };
static SDL_Surface *surface;

static void bitmap(Frame *sp,unsigned id,double pts,unsigned start,unsigned end,
                   int serial,int x,int y,int w,int h)
{
    AVSubtitle *sub=&sp->sub;
    sp->width=PIC_W;sp->height=PIC_H;sp->pts=pts;sp->serial=serial;
    sub->pts=id;sub->start_display_time=start;sub->end_display_time=end;
    sub->num_rects=1;sub->rects=av_calloc(1,sizeof(*sub->rects));
    AVSubtitleRect *r=av_mallocz(sizeof(*r));
    if (!sub->rects || !r) abort();
    sub->rects[0]=r;r->x=x;r->y=y;r->w=w;r->h=h;r->type=SUBTITLE_BITMAP;
    r->nb_colors=2;r->linesize[0]=64;r->data[0]=av_malloc(64*32);r->data[1]=av_mallocz(256*4);
    if (!r->data[0] || !r->data[1]) abort();
    for (int i=0;i<64*32;i++) r->data[0][i]=(i+i/64+id)%5!=0;
    ((uint32_t *)r->data[1])[1]=0xffe89426;
}

static void second_rect(Frame *sp)
{
    Frame second={0};
    bitmap(&second,13,0.,0,5000,4,8,5,3,3);
    sp->sub.rects=av_realloc_array(sp->sub.rects,2,sizeof(*sp->sub.rects));
    if (!sp->sub.rects) abort();
    sp->sub.rects[1]=second.sub.rects[0];sp->sub.num_rects=2;
    av_free(second.sub.rects);
}

static VideoState *sample(int kind)
{
    VideoState *is=av_mallocz(sizeof(*is));
    AVFormatContext *fmt=avformat_alloc_context();
    if (!is||!fmt||!(is->video_st=avformat_new_stream(fmt,NULL))||
        !(is->subtitle_st=avformat_new_stream(fmt,NULL))) abort();
    is->ic=fmt;is->width=W;is->height=H;
    is->videoq.serial=7;is->subtitleq.serial=4;
    if(frame_queue_init(&is->pictq,&is->videoq,2,1)<0 ||
       frame_queue_init(&is->subpq,&is->subtitleq,2,0)<0) abort();
    Frame *vp=&is->pictq.queue[0],*sp=&is->subpq.queue[0];
    is->pictq.size=1;is->subpq.size=1;
    vp->width=PIC_W;vp->height=PIC_H;vp->sar=(AVRational){1,1};
    vp->pts=0;vp->serial=7;vp->frame->format=AV_PIX_FMT_RGB24;
    vp->frame->width=PIC_W;vp->frame->height=PIC_H;
    if (av_frame_get_buffer(vp->frame,32)<0) abort();
    for(int y=0;y<PIC_H;y++)for(int x=0;x<PIC_W*3;x++)
        vp->frame->data[0][y*vp->frame->linesize[0]+x]=(x*3+y*7+17)&255;
    bitmap(sp,3,kind==6?1.:0.,0,5000,4,kind==5?-2:2,2,kind==5?21:5,4);
    second_rect(sp);
    if(kind==1){sp->width=0;sp->height=26;}
    if(kind==2){sp->width=33;sp->height=0;}
    if(kind==3){sp->width=sp->height=0;}
    if(kind==4){avsubtitle_free(&sp->sub);}
    if(kind==7){sp->sub.rects[0]->x=PIC_W;}
    if(kind==8){sp->width=23;sp->height=14;}
    if(kind==9){is->subpq.size=0;}
    return is;
}

static void release_sample(VideoState *is)
{
    frame_queue_destroy(&is->pictq);frame_queue_destroy(&is->subpq);
    SDL_DestroyTexture(is->sub_texture);SDL_DestroyTexture(is->vid_texture);
    sws_freeContext(is->sub_convert_ctx);avformat_free_context(is->ic);av_free(is);
}

#ifdef BITMAP_COST
#include <valgrind/callgrind.h>
#endif
int main(int argc,char **argv)
{
    int kind=argc>1?atoi(argv[1]):0;
    if(SDL_Init(SDL_INIT_VIDEO))abort();
    surface=SDL_CreateRGBSurfaceWithFormat(0,W,H,32,SDL_PIXELFORMAT_RGBA32);
    if(!surface||!(renderer=SDL_CreateSoftwareRenderer(surface))||SDL_GetRendererInfo(renderer,&renderer_info))abort();
    av_log_set_level(AV_LOG_QUIET);framedrop=0;show_status=0;
    VideoState *is=sample(kind);
    Frame *sp=&is->subpq.queue[0],*vp=&is->pictq.queue[0];
#ifdef BITMAP_COST
    if(argc==4){
        int dirty=atoi(argv[2]),n=atoi(argv[3]);video_image_display(is);
        CALLGRIND_START_INSTRUMENTATION;
        for(int i=0;i<n;i++){if(dirty)sp->uploaded=0;video_image_display(is);}
        CALLGRIND_DUMP_STATS;CALLGRIND_STOP_INSTRUMENTATION;
        printf("%d %d %d %d %d\n",n,dirty,sp->uploaded,sp->width,sp->height);
    }else
#endif
    for(int step=0;step<3;step++){
        SDL_SetRenderDrawColor(renderer,0,0,0,255);
        if(SDL_RenderClear(renderer)||feclearexcept(FE_ALL_EXCEPT))abort();
        video_image_display(is);int flags=fetestexcept(FE_ALL_EXCEPT);
        AVSubtitleRect *r=sp->sub.num_rects?sp->sub.rects[0]:NULL;
        int32_t fields[]={kind,step,sp->uploaded,vp->uploaded,sp->width,sp->height,
            sp->sub.num_rects,r?r->x:-1,r?r->y:-1,r?r->w:-1,r?r->h:-1,
            is->sub_texture!=NULL,is->sub_convert_ctx!=NULL,is->subpq.size,flags};
        uint8_t pixels[W*H*4];if(SDL_RenderReadPixels(renderer,NULL,SDL_PIXELFORMAT_RGBA32,pixels,4*W))abort();
        if(fwrite(fields,sizeof(fields),1,stdout)!=1||fwrite(pixels,sizeof(pixels),1,stdout)!=1)abort();
    }
    release_sample(is);SDL_DestroyRenderer(renderer);SDL_FreeSurface(surface);SDL_Quit();return 0;
}
