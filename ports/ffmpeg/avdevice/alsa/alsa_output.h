/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_alsa_pcm.h>
static AVFormatContext *ao_ctx(uint64_t h) { return (void *)(uintptr_t)h; }
static AlsaData *ao_state(uint64_t h) { return ao_ctx(h)->priv_data; }
bool ff_alsa_output_shape(uint64_t h,uint64_t *count,uint64_t *audio)
{
    AVFormatContext *s=ao_ctx(h);*count=s->nb_streams;*audio=s->nb_streams==1 && s->streams[0]->codecpar->codec_type==AVMEDIA_TYPE_AUDIO;
    return true;
}
bool ff_alsa_output_connect(uint64_t h,uint64_t *code,uint64_t *want,uint64_t *got)
{
    AVFormatContext *s=ao_ctx(h);AVCodecParameters *p=s->streams[0]->codecpar;
    unsigned rate=p->sample_rate;enum AVCodecID codec=p->codec_id;
    *want=rate;*code=ff_alsa_open(s,SND_PCM_STREAM_PLAYBACK,&rate,&p->ch_layout,&codec);*got=rate;
    return true;
}
bool ff_alsa_output_meta(uint64_t h,uint64_t rate) { avpriv_set_pts_info(ao_ctx(h)->streams[0],64,1,rate);return true; }
bool ff_alsa_output_release(uint64_t h) { ff_alsa_close(ao_ctx(h));return true; }
bool ff_alsa_output_state(uint64_t h,uint64_t p,uint64_t *frame,uint64_t *reorder,uint64_t *capacity,
                          uint64_t *cur,uint64_t *dts,uint64_t *duration,uint64_t *size)
{
    AlsaData *s=ao_state(h);AVPacket *pkt=(void *)(uintptr_t)p;
    *frame=s->frame_size;*reorder=s->reorder_func!=NULL;*capacity=s->reorder_buf_size;
    *cur=s->timestamp;*dts=pkt->dts;*duration=pkt->duration;*size=pkt->size;
    return true;
}
bool ff_alsa_output_storage(uint64_t h,uint64_t frames,uint64_t *code)
{ *code=ff_alsa_extend_reorder_buf(ao_state(h),frames);return true; }
bool ff_alsa_output_reorder(uint64_t h,uint64_t p,uint64_t frames)
{
    AlsaData *s=ao_state(h);s->reorder_func(((AVPacket *)(uintptr_t)p)->data,s->reorder_buf,frames);return true;
}
bool ff_alsa_output_send(uint64_t h,uint64_t p,uint64_t reorder,uint64_t at,uint64_t frames,uint64_t *code)
{
    AlsaData *s=ao_state(h);
    const uint8_t *buf=reorder?s->reorder_buf:((AVPacket *)(uintptr_t)p)->data;
    *code=snd_pcm_writei(s->h,buf+at*s->frame_size,frames);return true;
}
bool ff_alsa_output_recover(uint64_t h,uint64_t error,uint64_t *code)
{ *code=ff_alsa_xrun_recover(ao_ctx(h),(int)error);return true; }
bool ff_alsa_output_clock(uint64_t h,uint64_t value) { ao_state(h)->timestamp=value;return true; }
bool ff_alsa_output_position(uint64_t h,uint64_t *timestamp,uint64_t *queued,uint64_t *wall)
{
    AlsaData *s=ao_state(h);snd_pcm_sframes_t delay=0;
    *wall=av_gettime();snd_pcm_delay(s->h,&delay);*queued=delay;*timestamp=s->timestamp;return true;
}
bool ff_alsa_output_planar(uint64_t h,uint64_t st,uint64_t *planar)
{ *planar=av_sample_fmt_is_planar(ao_ctx(h)->streams[st]->codecpar->format);return true; }
static int audio_write_packet(AVFormatContext *ctx,AVPacket *pkt);
bool ff_alsa_output_uncoded(uint64_t h,uint64_t f,uint64_t *code)
{
    AVFrame *frame=(void *)(uintptr_t)f;
    AVPacket p={.data=frame->data[0],.size=frame->nb_samples*ao_state(h)->frame_size,
                .dts=frame->pkt_dts,.duration=frame->duration};
    *code=audio_write_packet(ao_ctx(h),&p);return true;
}
static av_cold int audio_write_header(AVFormatContext *ctx)
{
    uint64_t code;return vive_alsa_output_open((uintptr_t)ctx,AVERROR(EINVAL),AVERROR(EIO),&code)
        ? (int)code:AVERROR_BUG;
}
static int audio_write_packet(AVFormatContext *ctx,AVPacket *pkt)
{
    uint64_t code;return vive_alsa_output_packet((uintptr_t)ctx,(uintptr_t)pkt,AVERROR(EAGAIN),AVERROR(EIO),AVERROR(ENOMEM),&code)
        ? (int)code:AVERROR_BUG;
}
static int audio_write_frame(AVFormatContext *ctx,int index,AVFrame **frame,unsigned flags)
{
    uint64_t code;
    return vive_alsa_output_frame((uintptr_t)ctx,index,(uintptr_t)(frame?*frame:NULL),
                                  flags&AV_WRITE_UNCODED_FRAME_QUERY,AVERROR(EINVAL),&code) ? (int)code : AVERROR_BUG;
}
static void audio_get_output_timestamp(AVFormatContext *ctx,int stream,int64_t *dts,int64_t *wall)
{
    uint64_t tick,now;
    vive_alsa_output_timestamp((uintptr_t)ctx,&tick,&now);*dts=tick;*wall=now;
}
