/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_pulse.h>
static PulseData *pul_record(uint64_t h) {return ((AVFormatContext *)(uintptr_t)h)->priv_data;}
bool ff_pul_in_lock(uint64_t h,uint64_t *size)
{PulseData *s=pul_record(h);pa_threaded_mainloop_lock(s->mainloop);*size=s->fragment_size;return true;}
bool ff_pul_in_unlock(uint64_t h) {pa_threaded_mainloop_unlock(pul_record(h)->mainloop);return true;}
bool ff_pul_in_good(uint64_t h,uint64_t *ok)
{
    PulseData *s=pul_record(h);*ok=s->context && s->stream && PA_CONTEXT_IS_GOOD(pa_context_get_state(s->context)) &&
        PA_STREAM_IS_GOOD(pa_stream_get_state(s->stream));return true;
}
bool ff_pul_peek(uint64_t h,uint64_t *ok,uint64_t *ptr,uint64_t *n)
{
    const void *data=NULL;size_t size=0;*ok=pa_stream_peek(pul_record(h)->stream,&data,&size)==0;
    *ptr=(uintptr_t)data;*n=size;return true;
}
bool ff_pul_in_wait(uint64_t h){pa_threaded_mainloop_wait(pul_record(h)->mainloop);return true;}
bool ff_pul_drop(uint64_t h,uint64_t *ok){*ok=pa_stream_drop(pul_record(h)->stream)==0;return true;}
bool ff_pul_new(uint64_t p,uint64_t size,uint64_t *ok){*ok=av_new_packet((void *)(uintptr_t)p,size)>=0;return true;}
bool ff_pul_in_clock(uint64_t h,uint64_t *stamp)
{
    PulseData *s=pul_record(h);pa_usec_t delay=0;int neg=0;
    int64_t clock=av_gettime();
    pa_operation *op=pa_stream_update_timing_info(s->stream,NULL,NULL);
    if (op)pa_operation_unref(op);
    if (!pa_stream_get_latency(s->stream,&delay,&neg))clock+=neg?(int64_t)delay:-(int64_t)delay;
    *stamp=clock;return true;
}
bool ff_pul_copy(uint64_t p,uint64_t at,uint64_t source,uint64_t size)
{memcpy(((AVPacket *)(uintptr_t)p)->data+at,(const void *)(uintptr_t)source,size);return true;}
bool ff_pul_discard(uint64_t p){av_packet_unref((void *)(uintptr_t)p);return true;}
bool ff_pul_publish(uint64_t h,uint64_t p,uint64_t bytes,uint64_t stamp)
{
    PulseData *s=pul_record(h);AVPacket *pkt=(void *)(uintptr_t)p;av_shrink_packet(pkt,bytes);
    if (s->wallclock)pkt->pts=ff_timefilter_update(s->timefilter,(int64_t)stamp,s->last_period);
    s->last_period=bytes/s->pa_frame_size;return true;
}
static int pulse_read_packet(AVFormatContext *h,AVPacket *pkt)
{
    uint64_t code;
    return vive_pulse_capture_packet((uintptr_t)h,(uintptr_t)pkt,AVERROR_EXTERNAL,AVERROR(ENOMEM),&code) ? (int)code:AVERROR_BUG;
}
