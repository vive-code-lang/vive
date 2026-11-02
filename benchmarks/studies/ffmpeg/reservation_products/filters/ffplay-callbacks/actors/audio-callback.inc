#include <fenv.h>
static int s33_direct,s33_zero_once,s33_fault_once,s33_flip_clear,s33_pos;
static int64_t s33_now;
static FILE *s33_log,*s33_pcm;
extern int64_t __real_av_gettime_relative(void);
int64_t __wrap_av_gettime_relative(void);
int64_t __wrap_av_gettime_relative(void) { return s33_direct ? s33_now : __real_av_gettime_relative(); }
static void s33_open_log(void)
{
    s33_log=fopen(getenv("S33_LOG"),"w");
    s33_pcm=fopen(getenv("S33_RAW"),"wb");
    if(!s33_log||!s33_pcm)abort();
}
/* Run the compiled n8 SDL callback against owned, threaded-capable native queues. */
static void s33_push(VideoState *is,int samples,int serial,int number,int resample)
{
    Frame *slot=frame_queue_peek_writable(&is->sampq);if(!slot)abort();
    AVFrame *frame=slot->frame;
    frame->nb_samples=samples;frame->format=resample?AV_SAMPLE_FMT_FLTP:AV_SAMPLE_FMT_S16;
    frame->sample_rate=resample?44100:24000;av_channel_layout_default(&frame->ch_layout,2);
    if(av_frame_get_buffer(frame,0)<0)abort();
    for(int i=0;i<samples;++i)for(int channel=0;channel<2;++channel){
        int sample=((number*77+i*19+channel*37)%193)-96;
        if(resample)((float *)frame->data[channel])[i]=sample/128.0f;
        else ((int16_t *)frame->data[0])[i*2+channel]=sample*211;
    }
    slot->serial=serial;slot->pts=1.25+number*.03125;frame_queue_push(&is->sampq);
}
static void s33_direct_case(const char *name,int round)
{
    VideoState *is=av_mallocz(sizeof(*is));if(!is)abort();
    AVFormatContext *context=avformat_alloc_context();if(!context)abort();
    is->audio_st=avformat_new_stream(context,NULL);if(!is->audio_st)abort();
    if(packet_queue_init(&is->audioq)<0||frame_queue_init(&is->sampq,&is->audioq,SAMPLE_QUEUE_SIZE,1)<0)abort();
    packet_queue_start(&is->audioq);is->audio_tgt.freq=24000;is->audio_tgt.fmt=AV_SAMPLE_FMT_S16;
    av_channel_layout_default(&is->audio_tgt.ch_layout,2);av_channel_layout_default(&is->audio_src.ch_layout,2);
    is->audio_src.fmt=AV_SAMPLE_FMT_S16;is->audio_src.freq=24000;is->audio_tgt.frame_size=4;is->audio_tgt.bytes_per_sec=96000;
    is->av_sync_type=AV_SYNC_AUDIO_MASTER;is->show_mode=SHOW_MODE_VIDEO;is->audio_clock_serial=is->audioq.serial;
    is->audio_hw_buf_size=4096;is->audio_clock=2.125;is->audio_volume=SDL_MIX_MAXVOLUME;
    init_clock(&is->audclk,&is->audioq.serial);init_clock(&is->extclk,&is->extclk.serial);
    int converted=!strcmp(name,"resample-delay");
    s33_push(is,7,is->audioq.serial-1,0,0);
    for(int j=0;j<5;++j)s33_push(is,converted?(j?96:1):31+j*3,is->audioq.serial,j+1,converted);
    if(!strcmp(name,"bad-rate-resume")){
        /* The first current slot has an invalid declared source rate; the
         * next queued AVFrame has its genuine rate. */
        is->sampq.queue[1].frame->sample_rate=0;
    }
    if(!strcmp(name,"mix")||!strcmp(name,"mute-after-clear"))is->audio_volume=37;
    if(!strcmp(name,"muted"))is->muted=1;
    if(!strcmp(name,"volume-zero"))is->audio_volume=0;
    if(!strcmp(name,"waves")){is->show_mode=SHOW_MODE_WAVES;is->sample_array_index=SAMPLE_ARRAY_SIZE-3;}
    if(!strcmp(name,"pause"))is->paused=1;
    if(!strcmp(name,"abort"))packet_queue_abort(&is->audioq);
    if(!strcmp(name,"zero-decode"))s33_zero_once=1;
    if(!strcmp(name,"refused-decode"))s33_fault_once=1;
    if(!strcmp(name,"negative-old-index"))is->audio_buf_index=-1;
    if(!strcmp(name,"mute-after-clear"))s33_flip_clear=1;
    if(!strcmp(name,"qnan"))is->audio_clock=av_int2double(UINT64_C(0x7ff8000000000642));
    if(!strcmp(name,"snan"))is->audio_clock=av_int2double(UINT64_C(0x7ff0000000000642));
    int lengths[]={3,31,17,41,0,-3,64,148};
    if(!strcmp(name,"bad-rate-resume")){lengths[6]=250;lengths[7]=250;}
    if(!strcmp(name,"qnan")||!strcmp(name,"snan")){lengths[0]=0;lengths[1]=-3;}
    fesetround(round);s33_pos=0;fprintf(s33_log,"case\t%s\t%d\n",name,round);
    for(unsigned i=0;i<FF_ARRAY_ELEMS(lengths);++i){
        uint8_t dst[288];memset(dst,0x5d,sizeof(dst));s33_now=INT64_C(345678901)+137*i;
        if(!strcmp(name,"pause-remainder"))is->paused=i==1||i==2;
        if(!strcmp(name,"release-pause")&&i==1)is->paused=1;
        feclearexcept(FE_ALL_EXCEPT);
        sdl_audio_callback(is,dst+16,lengths[i]);
        int flags=fetestexcept(FE_ALL_EXCEPT);
        if(lengths[i]>0)fwrite(dst+16,1,lengths[i],s33_pcm);
        for(int j=0;j<16;++j)if(dst[j]!=0x5d||dst[16+FFMAX(lengths[i],0)+j]!=0x5d)abort();
        fprintf(s33_log,"probe\t%u\t%d\t%d\t%d\t%d\t%"PRIx64"\t%x\n",i,lengths[i],is->audio_write_buf_size,is->sampq.size,is->sample_array_index,av_double2int(is->audclk.pts),flags);
    }
    fprintf(s33_log,"sample-ring");
    for(int j=0;j<6;++j)fprintf(s33_log,"\t%d",is->sample_array[(is->sample_array_index-j-1+SAMPLE_ARRAY_SIZE)%SAMPLE_ARRAY_SIZE]);
    fprintf(s33_log,"\n");frame_queue_destroy(&is->sampq);packet_queue_destroy(&is->audioq);
    swr_free(&is->swr_ctx);av_freep(&is->audio_buf1);av_channel_layout_uninit(&is->audio_tgt.ch_layout);av_channel_layout_uninit(&is->audio_src.ch_layout);avformat_free_context(context);av_free(is);
}
int main(int argc,char **argv)
{
    if(argc!=2||strcmp(argv[1],"--audio-callback"))return ffplay_original_main(argc,argv);
    const int modes[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    const char *cases[]={"normal","mix","muted","volume-zero","waves","pause","abort","pause-remainder","release-pause","negative-old-index","resample-delay","qnan","snan","bad-rate-resume"};
    if(SDL_Init(SDL_INIT_AUDIO|SDL_INIT_TIMER)<0)return 70;
    av_log_set_level(AV_LOG_ERROR);s33_direct=1;s33_open_log();if(!s33_log)return 71;
    for(unsigned i=0;i<FF_ARRAY_ELEMS(modes);++i)for(unsigned j=0;j<FF_ARRAY_ELEMS(cases);++j)s33_direct_case(cases[j],modes[i]);
    fesetround(FE_TONEAREST);SDL_Quit();return 0;
}
