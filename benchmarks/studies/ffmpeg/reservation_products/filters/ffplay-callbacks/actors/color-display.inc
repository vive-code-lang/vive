#include <valgrind/callgrind.h>
#define main s24_direct_unused_main
#include "color-direct.inc"
#undef main
int main(int, char **);
int main(int argc, char **argv)
{
    if (argc!=3)return 77;
    int fresh=!strcmp(argv[2],"fresh"), n=fresh?256:2048;
    if (getenv("VIVE_FFPLAY_ROUNDS")) n=atoi(getenv("VIVE_FFPLAY_ROUNDS"));
    VideoState *s=av_mallocz(sizeof(*s));AVFrame *frame=av_frame_alloc();
    if (!s || !frame || s24_read_frame(argv[1],frame)<0 || SDL_Init(SDL_INIT_VIDEO)<0) return 78;
    window=SDL_CreateWindow("FFplay YUV display",0,0,frame->width,frame->height,SDL_WINDOW_SHOWN);
    renderer=SDL_CreateRenderer(window,-1,SDL_RENDERER_SOFTWARE);
    if (!renderer || SDL_GetRendererInfo(renderer,&renderer_info)<0)return 79;
    s->width=frame->width;s->height=frame->height;s->pictq.max_size=VIDEO_PICTURE_QUEUE_SIZE;s->pictq.size=1;
    Frame *vp=frame_queue_peek_last(&s->pictq);vp->frame=frame;vp->width=frame->width;vp->height=frame->height;vp->sar=(AVRational){1,1};
    frame->color_range=AVCOL_RANGE_MPEG;frame->colorspace=AVCOL_SPC_BT709;
    video_image_display(s);SDL_RenderPresent(renderer);
    Uint32 pixel=0;unsigned check=0;
    SDL_Rect center={frame->width/2,frame->height/2,1,1};
    CALLGRIND_START_INSTRUMENTATION;CALLGRIND_ZERO_STATS;
    for (int i=0;i<n;i++) {
        if (fresh) vp->uploaded=0;
        video_image_display(s);
        /* Deliver all native renderer commands and pixels in the original order. */
        SDL_RenderPresent(renderer);
        check+=(unsigned)vp->uploaded+(unsigned)SDL_GetYUVConversionMode();
    }
    CALLGRIND_STOP_INSTRUMENTATION;
    if(SDL_RenderReadPixels(renderer,&center,SDL_PIXELFORMAT_RGBA32,&pixel,sizeof(pixel))<0)return 80;
    printf("%d %s %s %dx%d center=%08" PRIx32 " state=%u\n",n,argv[2],renderer_info.name,frame->width,frame->height,pixel,check);
    SDL_DestroyTexture(s->vid_texture);SDL_DestroyRenderer(renderer);SDL_DestroyWindow(window);
    SDL_Quit();av_frame_free(&frame);av_free(s);return check!=(unsigned)n*4;
}
