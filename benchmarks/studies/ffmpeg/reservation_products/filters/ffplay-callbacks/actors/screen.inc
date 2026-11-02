#include <valgrind/callgrind.h>
#define main s25_direct_fixture_main
#include "screen-direct.inc"
#undef main
int main(int, char **);
int main(int argc,char **argv)
{
    if(argc!=4)return 79;
    VideoState *s=av_mallocz(sizeof(*s));AVFrame *v=av_frame_alloc(),*a=av_frame_alloc();
    AVFormatContext *ic=avformat_alloc_context();
    if(!s||!ic||!v||!a||read_media_frame(argv[2],AVMEDIA_TYPE_VIDEO,v)<0||read_media_frame(argv[3],AVMEDIA_TYPE_AUDIO,a)<0||SDL_Init(SDL_INIT_VIDEO)<0)return 80;
    const int opening=!strcmp(argv[1],"open"),pictures=!strcmp(argv[1],"video"),sound=!strcmp(argv[1],"waves");
    const int n=opening?32:128;default_width=v->width;default_height=v->height;input_filename="display-cost.nut";
    s->pictq.max_size=VIDEO_PICTURE_QUEUE_SIZE;s->pictq.size=1;
    Frame *vp=frame_queue_peek_last(&s->pictq);vp->frame=v;vp->width=v->width;vp->height=v->height;vp->sar=(AVRational){1,1};
    if(pictures)s->video_st=avformat_new_stream(ic,NULL);
    if(sound){s->audio_st=avformat_new_stream(ic,NULL);s->show_mode=SHOW_MODE_WAVES;s->paused=1;s->audio_tgt.freq=a->sample_rate;
        if(av_channel_layout_copy(&s->audio_tgt.ch_layout,&a->ch_layout)<0)return 81;
        unsigned count=(unsigned)FFMIN(SAMPLE_ARRAY_SIZE,a->nb_samples*a->ch_layout.nb_channels);
        memcpy(s->sample_array,a->data[0],count*sizeof(*s->sample_array));s->sample_array_index=count;}
    unsigned sum=0;Uint32 pixel=0;SDL_Rect center={v->width/2,v->height/2,1,1};
    if(opening){
        for(int i=0;i<n;i++){
            window=SDL_CreateWindow("unopened",0,0,32,24,SDL_WINDOW_HIDDEN);if(!window)return 82;
            screen_width=(i&1)?113:0;screen_height=(i&2)?71:0;window_title=(i&4)?"explicit":NULL;is_full_screen=0;s->width=s->height=0;
            CALLGRIND_START_INSTRUMENTATION;if(i==0)CALLGRIND_ZERO_STATS;
            video_open(s);
            CALLGRIND_STOP_INSTRUMENTATION;
            if(strcmp(SDL_GetWindowTitle(window),(i&4)?"explicit":input_filename))return 83;
            int width,height;SDL_GetWindowSize(window,&width,&height);if(width!=s->width||height!=s->height)return 84;
            sum+=(unsigned)(s->width+s->height);SDL_DestroyWindow(window);window=NULL;
        }
    }else{
        window=SDL_CreateWindow("player",0,0,v->width,v->height,SDL_WINDOW_SHOWN);renderer=SDL_CreateRenderer(window,-1,SDL_RENDERER_SOFTWARE);
        if(!renderer||SDL_GetRendererInfo(renderer,&renderer_info)<0)return 85;
        s->width=v->width;s->height=v->height;video_display(s);
        CALLGRIND_START_INSTRUMENTATION;CALLGRIND_ZERO_STATS;
        for(int i=0;i<n;i++)video_display(s);
        CALLGRIND_STOP_INSTRUMENTATION;
        if(SDL_RenderReadPixels(renderer,&center,SDL_PIXELFORMAT_RGBA32,&pixel,sizeof(pixel))<0)return 86;
        sum=s->width+s->height+!!vp->uploaded;SDL_DestroyTexture(s->vid_texture);SDL_DestroyTexture(s->vis_texture);SDL_DestroyRenderer(renderer);SDL_DestroyWindow(window);
    }
    printf("%s %d width=%d height=%d sum=%u center=%08"PRIx32"\n",argv[1],n,s->width,s->height,sum,pixel);
    av_channel_layout_uninit(&s->audio_tgt.ch_layout);avformat_free_context(ic);av_frame_free(&v);av_frame_free(&a);av_free(s);SDL_Quit();return 0;
}
