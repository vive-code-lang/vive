/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_pulse.h>
static AVFormatContext *pul_output(uint64_t h){return (void *)(uintptr_t)h;}
static PulseData *pul_play(uint64_t h){return pul_output(h)->priv_data;}
bool ff_pul_flush(uint64_t h,uint64_t *code){*code=pulse_flash_stream(pul_play(h));return true;}
bool ff_pul_out_clock_data(uint64_t h,uint64_t p,uint64_t *cur,uint64_t *dts,uint64_t *duration)
{
    AVFormatContext *s=pul_output(h);AVStream *st=s->streams[0];AVCodecParameters *c=st->codecpar;
    AVPacket *pkt=(void *)(uintptr_t)p;*cur=pul_play(h)->timestamp;*dts=pkt->dts;*duration=pkt->duration;
    if (!*duration) {
        int64_t samples=pkt->size/(av_get_bytes_per_sample(c->format)*c->ch_layout.nb_channels);
        *duration=av_rescale_q(samples,(AVRational){1,c->sample_rate},st->time_base);
    }
    return true;
}
bool ff_pul_out_clock(uint64_t h,uint64_t stamp){pul_play(h)->timestamp=stamp;return true;}
bool ff_pul_out_lock(uint64_t h,uint64_t *minreq,uint64_t *nonblock)
{PulseData *s=pul_play(h);pa_threaded_mainloop_lock(s->mainloop);*minreq=s->minreq;*nonblock=s->nonblocking;return true;}
bool ff_pul_out_unlock(uint64_t h){pa_threaded_mainloop_unlock(pul_play(h)->mainloop);return true;}
bool ff_pul_out_live(uint64_t h,uint64_t *good){*good=PA_STREAM_IS_GOOD(pa_stream_get_state(pul_play(h)->stream));return true;}
bool ff_pul_space(uint64_t h,uint64_t *space){*space=pa_stream_writable_size(pul_play(h)->stream);return true;}
bool ff_pul_out_wait(uint64_t h){pa_threaded_mainloop_wait(pul_play(h)->mainloop);return true;}
bool ff_pul_send(uint64_t h,uint64_t p,uint64_t *ok)
{
    AVPacket *pkt=(void *)(uintptr_t)p;*ok=pa_stream_write(pul_play(h)->stream,pkt->data,pkt->size,NULL,0,PA_SEEK_RELATIVE)==0;return true;
}
bool ff_pul_writable(uint64_t h,uint64_t amount)
{
    int64_t n=amount;avdevice_dev_to_app_control_message(pul_output(h),AV_DEV_TO_APP_BUFFER_WRITABLE,&n,sizeof(n));return true;
}
bool ff_pul_planar(uint64_t h,uint64_t st,uint64_t *planar){*planar=av_sample_fmt_is_planar(pul_output(h)->streams[st]->codecpar->format);return true;}
static int pulse_write_packet(AVFormatContext *h,AVPacket *p);
bool ff_pul_uncoded(uint64_t h,uint64_t f,uint64_t *code)
{
    AVFrame *frame=(void *)(uintptr_t)f;AVPacket p={.data=frame->data[0],.size=frame->nb_samples*
        av_get_bytes_per_sample(frame->format)*frame->ch_layout.nb_channels,.dts=frame->pkt_dts,.duration=frame->duration};
    *code=pulse_write_packet(pul_output(h),&p);return true;
}
bool ff_pul_out_timing(uint64_t h,uint64_t *stamp,uint64_t *wall,uint64_t *latency,uint64_t *negative)
{
    PulseData *s=pul_play(h);pa_usec_t delay=0;int neg=0;
    pa_threaded_mainloop_lock(s->mainloop);
    if (pa_stream_get_latency(s->stream,&delay,&neg)<0) {delay=0;neg=0;}
    *stamp=s->timestamp;pa_threaded_mainloop_unlock(s->mainloop);
    *wall=av_gettime();*latency=delay;*negative=neg;return true;
}
static int pulse_write_packet(AVFormatContext *h,AVPacket *p)
{
    uint64_t c;return vive_pulse_play_packet((uintptr_t)h,(uintptr_t)p,AVERROR(EAGAIN),AVERROR_EXTERNAL,&c)?(int)c:AVERROR_BUG;
}
static int pulse_write_frame(AVFormatContext *h,int idx,AVFrame **f,unsigned flags)
{
    uint64_t c;return vive_pulse_play_frame((uintptr_t)h,idx,(uintptr_t)(f?*f:NULL),flags&AV_WRITE_UNCODED_FRAME_QUERY,AVERROR(EINVAL),&c)?(int)c:AVERROR_BUG;
}
static void pulse_get_output_timestamp(AVFormatContext *h,int stream,int64_t *dts,int64_t *wall)
{
    uint64_t stamp,clock;vive_pulse_play_time((uintptr_t)h,&stamp,&clock);
    if (dts)*dts=stamp;if (wall)*wall=clock;
}
