/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_oal.h>
static AVFormatContext *oal_context(uint64_t h) {return (void *)(uintptr_t)h;}
static al_data *oal_private(uint64_t h) {return oal_context(h)->priv_data;}

static int oal_error(al_data *s)
{
    switch(alcGetError(s->device)) {
    case ALC_NO_ERROR:return 0;
    case ALC_INVALID_DEVICE:return AVERROR(ENODEV);
    case ALC_INVALID_CONTEXT:case ALC_INVALID_ENUM:case ALC_INVALID_VALUE:return AVERROR(EINVAL);
    case ALC_OUT_OF_MEMORY:return AVERROR(ENOMEM);
    default:return AVERROR(EIO);
    }
}
bool ff_oal_options(uint64_t h,uint64_t *list,uint64_t *bits,uint64_t *channels)
{al_data *s=oal_private(h);*list=s->list_devices;*bits=s->sample_size;*channels=s->channels;return true;}
bool ff_oal_names(uint64_t *first) {*first=(uintptr_t)alcGetString(NULL,ALC_CAPTURE_DEVICE_SPECIFIER);return true;}
bool ff_oal_show(uint64_t h,uint64_t name,uint64_t *length)
{
    const char *s=(void *)(uintptr_t)name;*length=strlen(s);
    if(*length)av_log(oal_context(h),AV_LOG_INFO,"  %s\n",s);
    return true;
}
bool ff_oal_open(uint64_t h,uint64_t kind,uint64_t *exists,uint64_t *code)
{
    static const ALCenum formats[]={0,AL_FORMAT_MONO8,AL_FORMAT_STEREO8,AL_FORMAT_MONO16,AL_FORMAT_STEREO16};
    AVFormatContext *ctx=oal_context(h);al_data *s=ctx->priv_data;
    s->sample_format=formats[kind];
    s->device=alcCaptureOpenDevice(ctx->url[0]?ctx->url:NULL,s->sample_rate,s->sample_format,s->sample_rate);
    *exists=s->device!=NULL;*code=oal_error(s);return true;
}
bool ff_oal_stream(uint64_t h,uint64_t bits,uint64_t channels,uint64_t step,uint64_t *ok)
{
    AVStream *st=avformat_new_stream(oal_context(h),NULL);*ok=st!=NULL;
    if(st) {
        al_data *s=oal_private(h);
        avpriv_set_pts_info(st,64,1,1000000);
        st->codecpar->codec_type=AVMEDIA_TYPE_AUDIO;st->codecpar->ch_layout.nb_channels=channels;
        st->codecpar->sample_rate=s->sample_rate;st->codecpar->codec_id=bits==8 ? AV_CODEC_ID_PCM_U8 : AV_NE(AV_CODEC_ID_PCM_S16BE,AV_CODEC_ID_PCM_S16LE);
        s->sample_step=step;
    }
    return true;
}
bool ff_oal_start(uint64_t h,uint64_t *code)
{al_data *s=oal_private(h);alcCaptureStart(s->device);*code=oal_error(s);return true;}
bool ff_oal_stop(uint64_t h){alcCaptureStop(oal_private(h)->device);return true;}
bool ff_oal_close(uint64_t h){al_data *s=oal_private(h);alcCaptureCloseDevice(s->device);s->device=NULL;return true;}
bool ff_oal_config(uint64_t h,uint64_t *open,uint64_t *nonblock,uint64_t *step)
{al_data *s=oal_private(h);*open=s->device!=NULL;*nonblock=!!(oal_context(h)->flags&AVFMT_FLAG_NONBLOCK);*step=s->sample_step;return true;}
bool ff_oal_count(uint64_t h,uint64_t *code,uint64_t *frames)
{
    al_data *s=oal_private(h);ALCint n=0;
    alcGetIntegerv(s->device,ALC_CAPTURE_SAMPLES,1,&n);*code=oal_error(s);*frames=n;return true;
}
bool ff_oal_wait(void){av_usleep(1000);return true;}
bool ff_oal_allocate(uint64_t p,uint64_t bytes,uint64_t *code)
{
    AVPacket *pkt=(void *)(uintptr_t)p;*code=av_new_packet(pkt,bytes);
    if(!*code)pkt->pts=av_gettime();return true;
}
bool ff_oal_read(uint64_t h,uint64_t p,uint64_t frames,uint64_t *code)
{
    al_data *s=oal_private(h);AVPacket *pkt=(void *)(uintptr_t)p;
    alcCaptureSamples(s->device,pkt->data,frames);*code=oal_error(s);return true;
}
bool ff_oal_discard(uint64_t p){av_packet_unref((void *)(uintptr_t)p);return true;}
static int read_header(AVFormatContext *ctx)
{
    uint64_t code;return vive_oal_input_open((uintptr_t)ctx,AVERROR_EXIT,AVERROR(EINVAL),AVERROR(ENOMEM),AVERROR(ENODEV),&code)
        ? (int)code:AVERROR_BUG;
}
static int read_packet(AVFormatContext *ctx,AVPacket *p)
{
    uint64_t code;return vive_oal_input_packet((uintptr_t)ctx,(uintptr_t)p,AVERROR(EAGAIN),AVERROR(EINVAL),&code)
        ? (int)code:AVERROR_BUG;
}
static int read_close(AVFormatContext *ctx)
{uint64_t code;return vive_oal_input_close((uintptr_t)ctx,&code)?(int)code:AVERROR_BUG;}
