/* Run the original FFplay routines against real decoded AVFrames and an SDL window.
 * The injectable reentries take place after the actual SDL operation returns. */
#include "screen-tap.h"
static int read_media_frame(const char *name, enum AVMediaType type, AVFrame *f)
{
    AVFormatContext *ic=NULL;AVCodecContext *ctx=NULL;const AVCodec *codec=NULL;AVPacket *pkt=av_packet_alloc();
    int idx,rc=avformat_open_input(&ic,name,NULL,NULL);
    if(rc<0 || (rc=avformat_find_stream_info(ic,NULL))<0 || (idx=rc=av_find_best_stream(ic,type,-1,-1,&codec,0))<0)goto done;
    ctx=avcodec_alloc_context3(codec);
    if(!ctx || (rc=avcodec_parameters_to_context(ctx,ic->streams[idx]->codecpar))<0 || (rc=avcodec_open2(ctx,codec,NULL))<0)goto done;
    while((rc=av_read_frame(ic,pkt))>=0){
        if(pkt->stream_index==idx){
            rc=avcodec_send_packet(ctx,pkt);if(rc>=0)rc=avcodec_receive_frame(ctx,f);
            if(rc!=AVERROR(EAGAIN))break;
        }
        av_packet_unref(pkt);
    }
done:
    av_packet_free(&pkt);avcodec_free_context(&ctx);avformat_close_input(&ic);return rc;
}
static int position_change, clear_change;
static void during_position(void *data){if(position_change>=0)is_full_screen=position_change;}
static void during_clear(void *data){
    VideoState *s=data;
    if(clear_change==1)s->video_st=NULL;
    if(clear_change==2)s->show_mode=SHOW_MODE_WAVES;
}
static int geometry_probe(void)
{
#if CONFIG_LIBVIVE_FFPLAY_SCREEN
    static const int sizes[]={0,-1,INT_MIN,1,64,113,INT_MAX};
    unsigned total=0;
    for(size_t a=0;a<FF_ARRAY_ELEMS(sizes);++a)for(size_t b=0;b<FF_ARRAY_ELEMS(sizes);++b)
        for(size_t c=0;c<FF_ARRAY_ELEMS(sizes);++c)for(size_t d=0;d<FF_ARRAY_ELEMS(sizes);++d){
            uint64_t width=0,height=0;
            int ok=vive_play_screen_size(sizes[a],sizes[b],sizes[c],sizes[d],&width,&height);
            int x=sizes[a]?sizes[a]:sizes[c],y=sizes[b]?sizes[b]:sizes[d];
            if(!ok||(int)width!=x||(int)height!=y)return 81;
            printf("%d %d %d %d %d %d\n",sizes[a],sizes[b],sizes[c],sizes[d],(int)width,(int)height);
            ++total;
        }
    return total!=2401;
#else
    return 82;
#endif
}
int main(int,char **);
int main(int argc,char **argv)
{
    if(argc==2 && !strcmp(argv[1],"geometry"))return geometry_probe();
    if(argc!=10)return 83;
    const char *mode=argv[3],*reenter=argv[8],*title=argv[9];
    VideoState *s=av_mallocz(sizeof(*s));AVFormatContext *ic=avformat_alloc_context();AVFrame *v=av_frame_alloc(),*a=av_frame_alloc();int result=0;
    if(!s||!ic||!v||!a||read_media_frame(argv[1],AVMEDIA_TYPE_VIDEO,v)<0||read_media_frame(argv[2],AVMEDIA_TYPE_AUDIO,a)<0||a->format!=AV_SAMPLE_FMT_S16){result=84;goto done;}
    AVStream *vs=avformat_new_stream(ic,NULL),*as=avformat_new_stream(ic,NULL);
    if(!vs||!as){result=85;goto done;}
    if(SDL_Init(SDL_INIT_VIDEO)<0){result=86;goto done;}
    window=SDL_CreateWindow("Unopened fixture",1,2,32,24,SDL_WINDOW_HIDDEN|SDL_WINDOW_RESIZABLE);
    renderer=SDL_CreateRenderer(window,-1,SDL_RENDERER_ACCELERATED|SDL_RENDERER_PRESENTVSYNC);
    if(!renderer)renderer=SDL_CreateRenderer(window,-1,0);
    if(!renderer || SDL_GetRendererInfo(renderer,&renderer_info)<0){result=87;goto done;}
    input_filename="screen-input.nut";window_title=!strcmp(title,"preset")?"Chosen direct title":NULL;
    default_width=v->width;default_height=v->height;screen_width=atoi(argv[4]);screen_height=atoi(argv[5]);
    screen_left=17;screen_top=29;is_full_screen=atoi(argv[6]);s->width=atoi(argv[7]);s->height=s->width?24:0;
    position_change=!strcmp(reenter,"enable-full")?1:!strcmp(reenter,"disable-full")?0:-1;
    clear_change=!strcmp(reenter,"remove-video")?1:!strcmp(reenter,"switch-waves")?2:0;
    struct ScreenTap tap={&s->width,&s->height,s,during_position,during_clear};SDL_SetWindowData(window,"s25-window-state",&tap);
    s->pictq.max_size=VIDEO_PICTURE_QUEUE_SIZE;s->pictq.size=1;
    Frame *vp=frame_queue_peek_last(&s->pictq);vp->frame=v;vp->width=v->width;vp->height=v->height;vp->sar=(AVRational){1,1};
    s->paused=1;s->last_i_start=0;s->audio_tgt.freq=a->sample_rate;
    if(av_channel_layout_copy(&s->audio_tgt.ch_layout,&a->ch_layout)<0){result=88;goto done;}
    unsigned n=(unsigned)FFMIN(SAMPLE_ARRAY_SIZE,a->nb_samples*a->ch_layout.nb_channels);
    memcpy(s->sample_array,a->data[0],n*sizeof(*s->sample_array));s->sample_array_index=n;
    s->audio_st=!strcmp(mode,"empty")||!strcmp(mode,"video")?NULL:as;
    s->video_st=!strcmp(mode,"av")||!strcmp(mode,"video")?vs:NULL;
    s->show_mode=!strcmp(mode,"waves")?SHOW_MODE_WAVES:!strcmp(mode,"rdft")?SHOW_MODE_RDFT:SHOW_MODE_VIDEO;
    for(int i=0;i<2;i++){
        video_display(s);int ww=0,wh=0;SDL_GetWindowSize(window,&ww,&wh);
        printf("%d stored=%d,%d actual=%d,%d title=%s aliases=%d full=%d uploaded=%d visual=%d frame=%d\n",
               i,s->width,s->height,ww,wh,SDL_GetWindowTitle(window),window_title==input_filename,
               !!(SDL_GetWindowFlags(window)&SDL_WINDOW_FULLSCREEN),vp->uploaded,!!s->vis_texture,!!s->vid_texture);
    }
done:
    if(s){SDL_DestroyTexture(s->vis_texture);SDL_DestroyTexture(s->vid_texture);av_tx_uninit(&s->rdft);av_freep(&s->real_data);av_freep(&s->rdft_data);av_channel_layout_uninit(&s->audio_tgt.ch_layout);}
    if(renderer)SDL_DestroyRenderer(renderer);if(window)SDL_DestroyWindow(window);SDL_Quit();
    avformat_free_context(ic);av_frame_free(&v);av_frame_free(&a);av_free(s);return result;
}
