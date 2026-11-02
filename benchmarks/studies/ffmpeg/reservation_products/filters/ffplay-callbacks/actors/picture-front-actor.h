/* Same translation unit as FFmpeg's static video_refresh and real AVFrameQueue. */
static void front_release(void *opaque, uint8_t *data)
{
    int tag = (int)(intptr_t)opaque;
    ++front_released;
    printf("release\t%d\t%d\n", tag, data[0]);
    av_free(data);
}

static void front_push(VideoState *is, int tag, int serial, uint64_t bits, AVBufferRef **held)
{
    Frame *fp = frame_queue_peek_writable(&is->pictq);
    AVFrame *f = fp->frame;
    uint8_t *data = av_malloc(8 * 8 * 4);
    if (!data) abort();
    for (int k = 0; k < 64; ++k) {
        data[4*k] = tag;
        data[4*k+1] = 8 * tag + (k & 7);
        data[4*k+2] = k;
        data[4*k+3] = 255;
    }
    f->buf[0] = av_buffer_create(data, 256, front_release, (void *)(intptr_t)tag, 0);
    if (!f->buf[0]) abort();
    f->format=AV_PIX_FMT_BGRA;
    f->width=f->height=8;
    f->data[0]=data;
    f->linesize[0]=32;
    f->sample_aspect_ratio=(AVRational){1,1};
    fp->serial=serial; fp->pts=av_int2double(bits); fp->duration=0.125;
    fp->width=fp->height=8; fp->format=f->format; fp->sar=f->sample_aspect_ratio;
    fp->pos=tag * 512; fp->uploaded=0; fp->flip_v=0;
    if (held) {
        *held=av_buffer_ref(f->buf[0]);
        if (!*held) abort();
    }
    frame_queue_push(&is->pictq);
}

static void front_observe(VideoState *is, int index, int64_t tick)
{
    double remaining=0.25;
    front_time=tick;
    feclearexcept(FE_ALL_EXCEPT);
    video_refresh(is,&remaining);
    int exceptions=fetestexcept(FE_ALL_EXCEPT);
    printf("state\t%d\t%"PRId64"\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%016"PRIx64"\t%016"PRIx64"\t%016"PRIx64"\t%016"PRIx64"\t%d\t%d\t%d\n",
        index,tick,is->videoq.serial,is->pictq.rindex,is->pictq.windex,is->pictq.rindex_shown,is->pictq.size,
        is->force_refresh,is->paused,is->step,is->frame_drops_late,front_stamps,front_presents,front_released,front_locked,
        av_double2int(is->frame_timer),av_double2int(remaining),av_double2int(is->vidclk.pts),
        av_double2int(is->extclk.pts),is->vidclk.serial,is->extclk.serial,exceptions);
}

static void front_case(int which)
{
    static const char *names[]={"empty","ordinary","stale-prefix","all-stale","stale-paused","shown-paused","qnan","snan","late-drop","one-step","disabled","other-mode","no-video","queue-wrap","midseek"};
    static const int64_t ticks[]={1000000,1062500,1125000,1375000,1500000};
    static const uint64_t finite[]={UINT64_C(0x4000000000000000), UINT64_C(0x4001000000000000), UINT64_C(0x4002000000000000), UINT64_C(0x4003000000000000)};
    AVBufferRef *held=NULL;
    VideoState *is=av_mallocz(sizeof(*is));
    if (!is) abort();
    front_time=1000000; front_stamps=front_presents=front_released=front_locked=0;
    is->ic=avformat_alloc_context();
    if (!is->ic) abort();
    AVStream *st=avformat_new_stream(is->ic,NULL);
    if (!st) abort();
    is->video_st=which==12?NULL:st;
    is->width=32; is->height=16; is->video_stream=0;
    is->av_sync_type=AV_SYNC_VIDEO_MASTER;is->max_frame_duration=10;
    is->show_mode=which==11?SHOW_MODE_RDFT:SHOW_MODE_VIDEO;
    is->read_pause_return=AVERROR(ENOSYS);
    if (packet_queue_init(&is->videoq)<0 || frame_queue_init(&is->pictq,&is->videoq,6,1)<0) abort();
    packet_queue_start(&is->videoq);
    packet_queue_flush(&is->videoq);
    init_clock(&is->vidclk,&is->videoq.serial);
    init_clock(&is->audclk,&is->audioq.serial);
    init_clock(&is->extclk,&is->extclk.serial);
    front_mutex=is->pictq.mutex;
    is->paused=(which==4 || which==5);
    is->step=which==9;
    is->frame_timer=which==8?0.0:0.75;
    framedrop=which==8;display_disable=which==10;show_status=0;
    printf("case\t%s\t%d\t%d\n",names[which],fegetround(),is->videoq.serial);
    int count=which==0?0:which==12?1:4;
    for (int k=0;k<count;++k) {
        int serial=is->videoq.serial;
        if ((which==2 || which==4) && k<2) --serial;
        if (which==3) --serial;
        uint64_t pts=finite[k];
        if ((which==6 || which==7) && k<2)
            pts=which==6?UINT64_C(0x7ff8000000000102):UINT64_C(0x7ff0000000000102);
        if (which==8) pts=av_double2int(2.0+k/128.0);
        front_push(is,k+1,serial,pts,k==0?&held:NULL);
    }
    if (which==5) frame_queue_next(&is->pictq);
    for (int i=0;i<5;++i) {
        if (i==0 || i==2) is->force_refresh=1;
        if (which==4 && i==2) is->paused=0;
        if (which==14 && i==1) {
            packet_queue_flush(&is->videoq);
            front_push(is,5,is->videoq.serial,av_double2int(5.0),NULL);
            front_push(is,6,is->videoq.serial,av_double2int(5.125),NULL);
        }
        if (which==13 && i==3) {
            front_push(is,5,is->videoq.serial,av_double2int(2.5),NULL);
            front_push(is,6,is->videoq.serial,av_double2int(2.625),NULL);
            front_push(is,7,is->videoq.serial,av_double2int(2.75),NULL);
        }
        front_observe(is,i,ticks[i]);
    }
    if (is->vid_texture) SDL_DestroyTexture(is->vid_texture);
    frame_queue_destroy(&is->pictq);
    front_mutex=NULL;
    packet_queue_destroy(&is->videoq);
    avformat_close_input(&is->ic);
    av_free(is);
    if (held) {
        printf("held\t%d\t%zu\t%d\t%d\n",av_buffer_get_ref_count(held),held->size,held->data[0],front_released);
        av_buffer_unref(&held);
    }
    printf("destroy\t%d\n",front_released);
    front_time=INT64_MIN;
}

int main(int argc,char **argv)
{
    if (argc<2 || strcmp(argv[1],"--picture-front")) return front_original_main(argc,argv);
    if (argc!=3) return 1;
    front_pixels=fopen(argv[2],"wb");
    if (!front_pixels) return 2;
    if (SDL_Init(SDL_INIT_VIDEO|SDL_INIT_AUDIO)) return 3;
    window=SDL_CreateWindow("FFplay picture front",0,0,32,16,0);
    renderer=window?SDL_CreateRenderer(window,-1,SDL_RENDERER_SOFTWARE):NULL;
    if (!renderer) return 4;
    int rounding[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    for (unsigned r=0;r<sizeof(rounding)/sizeof(rounding[0]);++r) {
        if (fesetround(rounding[r])) return 5;
        for (int i=0;i<15;++i) front_case(i);
    }
    if (fesetround(FE_TONEAREST)) return 6;
    fclose(front_pixels);
    SDL_DestroyRenderer(renderer);SDL_DestroyWindow(window);SDL_Quit();
    return 0;
}
