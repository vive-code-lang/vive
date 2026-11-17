/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_alsa_pcm.h>
static AVFormatContext *ac_ctx(uint64_t h) { return (void *)(uintptr_t)h; }
static AlsaData *ac_state(uint64_t h) { return ac_ctx(h)->priv_data; }
bool ff_alsa_vstream(uint64_t h,uint64_t *stream) { *stream=(uintptr_t)avformat_new_stream(ac_ctx(h),NULL);return true; }
bool ff_alsa_vconnect(uint64_t h,uint64_t *code,uint64_t *codec)
{
    AVFormatContext *ctx=ac_ctx(h);AlsaData *s=ctx->priv_data;
    enum AVCodecID id=ctx->audio_codec_id;
#if FF_API_ALSA_CHANNELS
    if (s->channels>0) { av_channel_layout_uninit(&s->ch_layout);s->ch_layout.nb_channels=s->channels; }
#endif
    *code=ff_alsa_open(ctx,SND_PCM_STREAM_CAPTURE,&s->sample_rate,&s->ch_layout,&id);
    *codec=id;
    return true;
}
bool ff_alsa_vmeta(uint64_t h,uint64_t st,uint64_t codec,uint64_t *code)
{
    AlsaData *s=ac_state(h);AVStream *stream=(void *)(uintptr_t)st;
    stream->codecpar->codec_type=AVMEDIA_TYPE_AUDIO;stream->codecpar->codec_id=codec;
    stream->codecpar->sample_rate=s->sample_rate;stream->codecpar->frame_size=s->frame_size;
    *code=av_channel_layout_copy(&stream->codecpar->ch_layout,&s->ch_layout);
    avpriv_set_pts_info(stream,64,1,1000000);
    return true;
}
bool ff_alsa_vclock(uint64_t h,uint64_t *ok)
{
    AlsaData *s=ac_state(h);s->timefilter=ff_timefilter_new(1000000.0/s->sample_rate,s->period_size,1.5E-6);
    *ok=s->timefilter!=NULL;return true;
}
bool ff_alsa_vrelease(uint64_t h) { ff_alsa_close(ac_ctx(h));return true; }
bool ff_alsa_vshape(uint64_t h,uint64_t *exists,uint64_t *used,uint64_t *frame,uint64_t *period)
{
    AlsaData *s=ac_state(h);*exists=s->pkt->data!=NULL;*used=s->pkt->size;*frame=s->frame_size;*period=s->period_size;
    return true;
}
bool ff_alsa_vallocate(uint64_t h,uint64_t bytes,uint64_t *code)
{
    AVPacket *p=ac_state(h)->pkt;*code=av_new_packet(p,bytes);if (!*code) p->size=0;return true;
}
bool ff_alsa_vlength(uint64_t h,uint64_t bytes) { ac_state(h)->pkt->size=bytes;return true; }
bool ff_alsa_vread(uint64_t h,uint64_t at,uint64_t frames,uint64_t *code)
{
    AlsaData *s=ac_state(h);*code=snd_pcm_readi(s->h,s->pkt->data+at,frames);return true;
}
bool ff_alsa_vrecover(uint64_t h,uint64_t error,uint64_t *code)
{ *code=ff_alsa_xrun_recover(ac_ctx(h),(int)error);return true; }
bool ff_alsa_vreset(uint64_t h) { ff_timefilter_reset(ac_state(h)->timefilter);return true; }
bool ff_alsa_vpublish(uint64_t h,uint64_t out,uint64_t period)
{
    AlsaData *s=ac_state(h);AVPacket *p=(void *)(uintptr_t)out;
    snd_pcm_sframes_t delay=0;
    av_packet_move_ref(p,s->pkt);
    int64_t now=av_gettime();
    snd_pcm_delay(s->h,&delay);
    now-=av_rescale(delay+(int64_t)period,1000000,s->sample_rate);
    p->pts=ff_timefilter_update(s->timefilter,now,s->last_period);
    s->last_period=period;
    return true;
}
static av_cold int audio_read_header(AVFormatContext *s)
{
    uint64_t code;return vive_alsa_capture_open((uintptr_t)s,AVERROR(ENOMEM),AVERROR(EIO),&code) ? (int)code : AVERROR_BUG;
}
static int audio_read_packet(AVFormatContext *s,AVPacket *p)
{
    uint64_t code;return vive_alsa_capture_packet((uintptr_t)s,(uintptr_t)p,AVERROR(EAGAIN),AVERROR(EIO),&code)
        ? (int)code : AVERROR_BUG;
}
