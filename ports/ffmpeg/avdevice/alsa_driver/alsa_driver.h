/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_ald.h>
typedef struct {
    AVFormatContext *ctx;
    snd_pcm_stream_t mode;
    unsigned *rate;
    const AVChannelLayout *layout;
    enum AVCodecID *codec;
    snd_pcm_format_t format;
    snd_pcm_t *pcm;
    snd_pcm_hw_params_t *hw;
} ALSAOpen;
static ALSAOpen *ald_job(uint64_t h) {return (void *)(uintptr_t)h;}
static AlsaData *ald_state(uint64_t h) {return ((AVFormatContext *)(uintptr_t)h)->priv_data;}

bool ff_ald_params(uint64_t h,uint64_t *format,uint64_t *supported,uint64_t *channels,uint64_t *bits,uint64_t *output)
{
    ALSAOpen *j=ald_job(h);
    if (*j->codec==AV_CODEC_ID_NONE) *j->codec=DEFAULT_CODEC_ID;
    j->format=codec_id_to_pcm_format(*j->codec);
    *format=(int)j->format;*supported=j->format!=SND_PCM_FORMAT_UNKNOWN;
    *channels=j->layout->nb_channels;*bits=av_get_bits_per_sample(*j->codec);*output=j->mode==SND_PCM_STREAM_PLAYBACK;
    return true;
}
bool ff_ald_open(uint64_t h,uint64_t *code)
{
    ALSAOpen *j=ald_job(h);const char *name=j->ctx->url[0]?j->ctx->url:"default";
    *code=snd_pcm_open(&j->pcm,name,j->mode,j->ctx->flags&AVFMT_FLAG_NONBLOCK ? SND_PCM_NONBLOCK : 0);
    return true;
}
bool ff_ald_allocate(uint64_t h,uint64_t *ok) {*ok=snd_pcm_hw_params_malloc(&ald_job(h)->hw)>=0;return true;}
bool ff_ald_apply_step(uint64_t h,uint64_t step,uint64_t *ok)
{
    ALSAOpen *j=ald_job(h);int rc;
    switch(step) {
    case 0: rc=snd_pcm_hw_params_any(j->pcm,j->hw);break;
    case 1: rc=snd_pcm_hw_params_set_access(j->pcm,j->hw,SND_PCM_ACCESS_RW_INTERLEAVED);break;
    case 2: rc=snd_pcm_hw_params_set_format(j->pcm,j->hw,j->format);break;
    case 3: rc=snd_pcm_hw_params_set_rate_near(j->pcm,j->hw,j->rate,NULL);break;
    default: rc=snd_pcm_hw_params_set_channels(j->pcm,j->hw,j->layout->nb_channels);break;
    }
    *ok=rc>=0;return true;
}
bool ff_ald_buffer_max(uint64_t h,uint64_t *ok,uint64_t *limit)
{
    snd_pcm_uframes_t n=0;
    *ok=snd_pcm_hw_params_get_buffer_size_max(ald_job(h)->hw,&n)>=0;*limit=n;
    return true;
}
bool ff_ald_set_buffer(uint64_t h,uint64_t size,uint64_t *ok,uint64_t *actual)
{
    ALSAOpen *j=ald_job(h);snd_pcm_uframes_t n=size;
    *ok=snd_pcm_hw_params_set_buffer_size_near(j->pcm,j->hw,&n)>=0;*actual=n;return true;
}
bool ff_ald_period_min(uint64_t h,uint64_t *ok,uint64_t *size)
{
    snd_pcm_uframes_t n=0;
    *ok=snd_pcm_hw_params_get_period_size_min(ald_job(h)->hw,&n,NULL)>=0;*size=n;return true;
}
bool ff_ald_set_period(uint64_t h,uint64_t period,uint64_t *ok,uint64_t *actual)
{
    ALSAOpen *j=ald_job(h);snd_pcm_uframes_t n=period;
    *ok=snd_pcm_hw_params_set_period_size_near(j->pcm,j->hw,&n,NULL)>=0;*actual=n;return true;
}
bool ff_ald_apply(uint64_t h,uint64_t *ok) {ALSAOpen *j=ald_job(h);*ok=snd_pcm_hw_params(j->pcm,j->hw)>=0;return true;}
bool ff_ald_hw_free(uint64_t h) {snd_pcm_hw_params_free(ald_job(h)->hw);return true;}
bool ff_ald_matrix(uint64_t h,uint64_t *channels)
{
    const AVChannelLayout *layout=ald_job(h)->layout;
    *channels=0;
    if (!av_channel_layout_compare(layout,&(AVChannelLayout)AV_CHANNEL_LAYOUT_5POINT0) ||
        !av_channel_layout_compare(layout,&(AVChannelLayout)AV_CHANNEL_LAYOUT_5POINT0_BACK) ||
        !av_channel_layout_compare(layout,&(AVChannelLayout)AV_CHANNEL_LAYOUT_5POINT1) ||
        !av_channel_layout_compare(layout,&(AVChannelLayout)AV_CHANNEL_LAYOUT_5POINT1_BACK) ||
        !av_channel_layout_compare(layout,&(AVChannelLayout)AV_CHANNEL_LAYOUT_7POINT1))
        *channels=layout->nb_channels;
    return true;
}

/* The ALSA context's fixed C callback has no userdata. Bind its shape here;
 * all permutations, including three-byte PCM, are the same Surface worker. */
#define ALSA_PERMUTATION(ch,width) \
static void ald_permute_##ch##_##width(const void *src,void *dst,int frames) \
{ \
    size_t size=(size_t)frames*ch*width; \
    vive_ald_reorder(src,size,dst,size,ch,width,frames); \
}
#define ALSA_WIDTHS(ch) ALSA_PERMUTATION(ch,1) ALSA_PERMUTATION(ch,2) ALSA_PERMUTATION(ch,3) ALSA_PERMUTATION(ch,4) ALSA_PERMUTATION(ch,8)
ALSA_WIDTHS(5)
ALSA_WIDTHS(6)
ALSA_WIDTHS(8)
#undef ALSA_WIDTHS
#undef ALSA_PERMUTATION
#define ALSA_SHAPES(ch) { [1]=ald_permute_##ch##_1, [2]=ald_permute_##ch##_2, [3]=ald_permute_##ch##_3, [4]=ald_permute_##ch##_4,[8]=ald_permute_##ch##_8 }
static void (*const alsa_permutations[9][9])(const void *,void *,int)={
    [5]=ALSA_SHAPES(5),[6]=ALSA_SHAPES(6),[8]=ALSA_SHAPES(8),
};
#undef ALSA_SHAPES

bool ff_ald_reorder_setup(uint64_t h,uint64_t channels,uint64_t width,uint64_t frames,uint64_t *ok)
{
    AlsaData *s=ald_job(h)->ctx->priv_data;
    s->reorder_func=alsa_permutations[channels][width];
    s->reorder_buf=av_malloc_array(frames,channels*width);
    s->reorder_buf_size=frames;
    *ok=s->reorder_buf!=NULL;
    return true;
}
bool ff_ald_publish(uint64_t h,uint64_t frame,uint64_t period,uint64_t *ok)
{
    ALSAOpen *j=ald_job(h);AlsaData *s=j->ctx->priv_data;
    s->pkt=av_packet_alloc();*ok=s->pkt!=NULL;
    if (*ok) {s->h=j->pcm;s->frame_size=frame;s->period_size=period;}
    return true;
}
bool ff_ald_rollback(uint64_t h)
{
    ALSAOpen *j=ald_job(h);AlsaData *s=j->ctx->priv_data;
    av_freep(&s->reorder_buf);snd_pcm_close(j->pcm);return true;
}
bool ff_ald_mode(uint64_t h,uint64_t *output) {*output=snd_pcm_stream(ald_state(h)->h)==SND_PCM_STREAM_PLAYBACK;return true;}
bool ff_ald_drain(uint64_t h) {AlsaData *s=ald_state(h);snd_pcm_nonblock(s->h,0);snd_pcm_drain(s->h);return true;}
bool ff_ald_close(uint64_t h)
{
    AlsaData *s=ald_state(h);
    av_freep(&s->reorder_buf);
#if CONFIG_ALSA_INDEV
    ff_timefilter_destroy(s->timefilter);
#endif
    snd_pcm_close(s->h);av_packet_free(&s->pkt);
    return true;
}
bool ff_ald_restart(uint64_t h,uint64_t *code) {*code=snd_pcm_prepare(ald_state(h)->h);return true;}
bool ff_ald_grow(uint64_t state,uint64_t frames,uint64_t *ok)
{
    AlsaData *s=(void *)(uintptr_t)state;
    void *new_buffer=av_realloc_array(s->reorder_buf,frames,s->frame_size);
    if (new_buffer) {s->reorder_buf=new_buffer;s->reorder_buf_size=frames;}
    *ok=new_buffer!=NULL;return true;
}

av_cold int ff_alsa_open(AVFormatContext *ctx,snd_pcm_stream_t mode,unsigned *rate,const AVChannelLayout *layout,enum AVCodecID *codec)
{
    ALSAOpen j={.ctx=ctx,.mode=mode,.rate=rate,.layout=layout,.codec=codec};uint64_t code;
    return vive_ald_open((uintptr_t)&j,ALSA_BUFFER_SIZE_MAX,AVERROR(ENOSYS),AVERROR(EIO),&code) ? (int)code:AVERROR_BUG;
}
av_cold int ff_alsa_close(AVFormatContext *ctx)
{uint64_t code;return vive_ald_close((uintptr_t)ctx,&code) ? (int)code:AVERROR_BUG;}
int ff_alsa_xrun_recover(AVFormatContext *ctx,int error)
{uint64_t code;return vive_ald_recover((uintptr_t)ctx,error,-EPIPE,-ESTRPIPE,&code) ? (int)code:AVERROR_BUG;}
int ff_alsa_extend_reorder_buf(AlsaData *s,int min_size)
{uint64_t code;return vive_ald_reserve((uintptr_t)s,s->reorder_buf_size,min_size,AVERROR(ENOMEM),&code) ? (int)code:AVERROR_BUG;}
