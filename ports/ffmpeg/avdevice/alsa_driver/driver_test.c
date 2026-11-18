/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <alsa/asoundlib.h>
#include "libavdevice/avdevice.h"
#include "libavdevice/alsa.h"
#include "libavformat/mux.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int opened,closed,fail_channels,prepared,missing,free_hints;
static void require(int b,const char *message) {if (!b) {fprintf(stderr,"alsa driver: %s\n",message);exit(1);}}
int __real_snd_pcm_open(snd_pcm_t **,const char*,snd_pcm_stream_t,int);
int __wrap_snd_pcm_open(snd_pcm_t **h,const char *name,snd_pcm_stream_t mode,int flags)
{
    require(!strcmp(name,"null"),"only virtual null PCM may open");
    int code=__real_snd_pcm_open(h,name,mode,flags);if (!code)opened++;return code;
}
int __real_snd_pcm_close(snd_pcm_t *);
int __wrap_snd_pcm_close(snd_pcm_t *h) {closed++;return __real_snd_pcm_close(h);}
int __real_snd_pcm_hw_params_set_channels(snd_pcm_t *,snd_pcm_hw_params_t *,unsigned);
int __wrap_snd_pcm_hw_params_set_channels(snd_pcm_t *h,snd_pcm_hw_params_t *p,unsigned n)
{return fail_channels?-EINVAL:__real_snd_pcm_hw_params_set_channels(h,p,n);}
int __wrap_snd_pcm_prepare(snd_pcm_t *h) {prepared++;return 0;}

struct Hint {const char *name,*desc,*io;};
static struct Hint rows[]={
    {"default","Shared\nDefault PCM",NULL},{"virtual-in","Input\nGenerated source","Input"},
    {"virtual-out","Syn. output","Output"},{"sparse",NULL,"Output"},{NULL,"missing name",NULL}
};
int __wrap_snd_device_name_hint(int card,const char *iface,void ***hints)
{
    require(card==-1 && !strcmp(iface,"pcm"),"private hints");
    int n=missing?5:3;void **out=calloc(n+1,sizeof(*out));
    for(int i=0;i<n;i++)out[i]=&rows[i];
    *hints=out;return 0;
}
char *__wrap_snd_device_name_get_hint(const void *hint,const char *id)
{
    const struct Hint *h=hint;
    const char *v=!strcmp(id,"NAME")?h->name:!strcmp(id,"DESC")?h->desc:h->io;
    return v?strdup(v):NULL;
}
int __wrap_snd_device_name_free_hint(void **hints){free(hints);free_hints++;return 0;}

static void listing(int input,int incomplete)
{
    AVDeviceInfoList *list=NULL;missing=incomplete;free_hints=0;
    int n=input?avdevice_list_input_sources(av_find_input_format("alsa"),NULL,NULL,&list):
        avdevice_list_output_sinks(av_guess_format("alsa",NULL,NULL),NULL,NULL,&list);
    require(n==(input?2:2+incomplete) && list && list->default_device==0 && free_hints==1,"hint ownership/filtering");
    for(int i=0;i<n;i++)printf("hint %s %s\n",list->devices[i]->device_name,list->devices[i]->device_description);
    if (incomplete && !input)require(!strcmp(list->devices[2]->device_description,"sparse"),"missing optional hint description");
    avdevice_free_list_devices(&list);
}

static void run_format(enum AVCodecID id,int channels,int reject)
{
    AVFormatContext *s=NULL;
    require(!avformat_alloc_output_context2(&s,NULL,"alsa","null"),"ALSA null context");
    AlsaData *a=s->priv_data;AVChannelLayout layout;
    av_channel_layout_default(&layout,channels);unsigned rate=48000;enum AVCodecID choice=id;
    int code=ff_alsa_open(s,SND_PCM_STREAM_PLAYBACK,&rate,&layout,&choice);
    require(code==reject,"negotiation status");
    if (!code) {
        int width=av_get_bits_per_sample(id)/8;require(a->frame_size==width*channels && a->period_size>0,"period and frame shape");
        uint8_t data[8*8*2],expected[sizeof(data)];
        for(unsigned i=0;i<sizeof(data);i++)data[i]=i*7+1;
        int permute=channels==5 || channels==6 || channels==8;
        if (permute) {
            require(a->reorder_func!=NULL,"channel reorder chosen");
            static const int map51[]={0,1,4,5,2,3,6,7}, map50[]={0,1,3,4,2};
            const int *map=channels==5?map50:map51;
            for(int f=0;f<2;f++)for(int c=0;c<channels;c++)
                memcpy(expected+(f*channels+c)*width,data+(f*channels+map[c])*width,width);
            a->reorder_func(data,a->reorder_buf,2);
            require(!memcmp(a->reorder_buf,expected,2*a->frame_size),"sample-preserving byte permutation");
            int requested=a->reorder_buf_size+1;
            require(!ff_alsa_extend_reorder_buf(a,requested) && a->reorder_buf_size>=requested,"reorder growth");
        }
        prepared=0;
        require(ff_alsa_xrun_recover(s,-EPIPE)==0 && prepared==1,"xrun recovery");
        require(ff_alsa_xrun_recover(s,-ESTRPIPE)<0 && ff_alsa_xrun_recover(s,-EIO)==-EIO,"unrecoverable errors");
        ff_alsa_close(s);
    }
    require(opened==closed,"failed and successful negotiation clean up");
    av_channel_layout_uninit(&layout);avformat_free_context(s);
    printf("format %s channels %d status %d\n",avcodec_get_name(id),channels,code);
}
int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    avdevice_register_all();
    if(!strcmp(argv[1],"paired")) {
        listing(1,0);listing(0,0);run_format(AV_CODEC_ID_PCM_S16LE,2,0);
        run_format(AV_CODEC_ID_PCM_U8,5,0);run_format(AV_CODEC_ID_PCM_F32LE,8,0);
        run_format(AV_CODEC_ID_FLAC,2,AVERROR(ENOSYS));
        fail_channels=1;run_format(AV_CODEC_ID_PCM_S16LE,2,AVERROR(EIO));
    } else {
        listing(0,1);run_format(AV_CODEC_ID_PCM_S24BE,6,0);run_format(AV_CODEC_ID_PCM_F64LE,8,0);
    }
    return 0;
}
