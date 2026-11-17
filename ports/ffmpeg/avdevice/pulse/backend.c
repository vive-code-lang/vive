/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <pulse/pulseaudio.h>
#include "libavdevice/avdevice.h"
#include "libavformat/demux.h"
#include "libavformat/mux.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int markers[4];
#define LOOP ((pa_threaded_mainloop *)&markers[0])
#define CONTEXT ((pa_context *)&markers[1])
#define STREAM ((pa_stream *)&markers[2])
#define OP ((pa_operation *)&markers[3])
struct Chunk {const uint8_t *data;size_t bytes;};
static const uint8_t bytes[]={1,3,5,7,9,11,13,15,17,19};
static struct Chunk chunks[5];
static int locks,waits,idx,dead,fail_peek,fail_drop,fail_write,fail_latency,negative,no_op,reads;
static size_t writable,after_write,notifications;
static uint8_t wire[64];
static size_t emitted;
void pulse_test_in(AVFormatContext *,pa_threaded_mainloop *,pa_context *,pa_stream *);
void pulse_test_in_done(AVFormatContext *);
void pulse_test_out(AVFormatContext *,pa_threaded_mainloop *,pa_stream *,int);
static void must(int b,const char *why){if(!b){fprintf(stderr,"Pulse fixture: %s\n",why);exit(1);}}
int64_t __wrap_av_gettime(void){return 10000000;}
void pa_threaded_mainloop_lock(pa_threaded_mainloop *m){must(m==LOOP && !locks,"lock");locks++;}
void pa_threaded_mainloop_unlock(pa_threaded_mainloop *m){must(m==LOOP && locks==1,"unlock");locks--;}
void pa_threaded_mainloop_wait(pa_threaded_mainloop *m)
{must(m==LOOP && locks==1,"wait");waits++;if(reads)idx++;else if(dead==2)dead=1;else writable=16;}
pa_context_state_t pa_context_get_state(const pa_context *c){must(c==CONTEXT && locks,"status");return dead==1?PA_CONTEXT_FAILED:PA_CONTEXT_READY;}
pa_stream_state_t pa_stream_get_state(const pa_stream *s){must(s==STREAM && locks,"stream status");return dead==1?PA_STREAM_FAILED:PA_STREAM_READY;}
int pa_stream_peek(pa_stream *s,const void **data,size_t *n)
{must(s==STREAM && locks && idx<5,"peek");if(fail_peek)return -1;*data=chunks[idx].data;*n=chunks[idx].bytes;return 0;}
int pa_stream_drop(pa_stream *s){must(s==STREAM && locks && idx<5,"drop");idx++;return fail_drop?-1:0;}
pa_operation *pa_stream_update_timing_info(pa_stream *s,pa_stream_success_cb_t cb,void *u)
{must(s==STREAM && locks,"timing update");return no_op?NULL:OP;}
void pa_operation_unref(pa_operation *op){must(op==OP,"timing operation lifetime");}
int pa_stream_get_latency(pa_stream *s,pa_usec_t *lat,int *neg)
{must(s==STREAM && locks,"latency");if(fail_latency)return -1;*lat=6;*neg=negative;return 0;}
size_t pa_stream_writable_size(const pa_stream *s){must(s==STREAM && locks,"writable state");return writable;}
int pa_stream_write(pa_stream *s,const void *data,size_t n,pa_free_cb_t cb,int64_t offset,pa_seek_mode_t mode)
{
    must(s==STREAM && locks && offset==0 && mode==PA_SEEK_RELATIVE,"write");
    if(fail_write)return -1;
    must(emitted+n<=sizeof(wire),"packet output capacity");memcpy(wire+emitted,data,n);emitted+=n;
    writable=after_write;return 0;
}
static int writable_cb(AVFormatContext *ctx,int type,void *data,size_t n)
{
    must(type==AV_DEV_TO_APP_BUFFER_WRITABLE && n==sizeof(int64_t),"app notification");
    notifications=*(int64_t*)data;return 0;
}
static void capture_case(int mode)
{
    const FFInputFormat *d=ffifmt(av_find_input_format("pulse"));
    AVFormatContext *ctx=avformat_alloc_context();ctx->iformat=&d->p;
    ctx->priv_data=av_mallocz(d->priv_data_size);
    pulse_test_in(ctx,LOOP,CONTEXT,STREAM);
    dead=fail_peek=fail_drop=waits=idx=negative=no_op=0;reads=1;
    memset(chunks,0,sizeof(chunks));
    if(mode==0){chunks[1]=(struct Chunk){NULL,4};chunks[2]=(struct Chunk){bytes,3};chunks[3]=(struct Chunk){bytes+3,5};}
    if(mode==1){chunks[0]=(struct Chunk){bytes,6};chunks[1]=(struct Chunk){bytes+6,4};negative=1;}
    if(mode==2)chunks[0]=(struct Chunk){bytes,9};
    if(mode==3)dead=1;
    if(mode==4)fail_peek=1;
    if(mode==5){fail_drop=1;chunks[0]=(struct Chunk){bytes,8};}
    if(mode==6){no_op=1;chunks[0]=(struct Chunk){bytes,8};}
    AVPacket *p=av_packet_alloc();
    int ret=d->read_packet(ctx,p);
    if(mode==0 || mode==1 || mode==6) {
        int n=mode==1?6:8;must(!ret && p->size==n && !memcmp(bytes,p->data,n),"fragment assembly");
        must(p->pts==10000000+(negative?6:-6),"capture timestamp");
        if(mode==1)must(idx==1,"overflow fragment kept for next packet");
    } else must(ret==AVERROR_EXTERNAL && !p->size,"capture error releases partial packet");
    must(!locks,"unlocked after capture");
    printf("capture %d %d %d %d %"PRId64"\n",mode,idx,ret,p->size,p->pts);
    av_packet_free(&p);pulse_test_in_done(ctx);avformat_free_context(ctx);
}

static void playback_case(int mode)
{
    AVFormatContext *ctx=NULL;must(!avformat_alloc_output_context2(&ctx,NULL,"pulse","fake"),"registered output");
    const FFOutputFormat *d=ffofmt(ctx->oformat);AVStream *st=avformat_new_stream(ctx,NULL);
    st->codecpar->sample_rate=48000;st->codecpar->format=AV_SAMPLE_FMT_S16;st->codecpar->ch_layout.nb_channels=2;
    st->time_base=(AVRational){1,48000};ctx->control_message_cb=writable_cb;
    pulse_test_out(ctx,LOOP,STREAM,mode==1);
    AVPacket p={.data=(uint8_t*)bytes,.size=8,.dts=100,.duration=0};
    reads=waits=emitted=notifications=dead=fail_write=fail_latency=negative=0;
    writable=16;after_write=12;
    if(mode==1 || mode==2)writable=0;
    if(mode==3)fail_write=1;
    if(mode==4)dead=1;
    if(mode==5)writable=(size_t)-1;
    if(mode==6){writable=0;dead=2;}
    int ret=d->write_packet(ctx,&p);
    if(mode==1)must(ret==AVERROR(EAGAIN),"nonblocking backpressure");
    else if(mode>=3 && mode<=6)must(ret==AVERROR_EXTERNAL,"external stream failure");
    else {
        must(!ret && emitted==8 && !memcmp(bytes,wire,8) && notifications==12,"sent packet and writable notification");
        int64_t pts,wall;
        for(negative=0;negative<2;negative++) {
            d->get_output_timestamp(ctx,0,&pts,&wall);must(pts==(negative?108:96) && wall==10000000,"signed output latency");
        }
        if(mode==7){fail_latency=1;d->get_output_timestamp(ctx,0,&pts,&wall);must(pts==102,"missing latency");}
        must(!d->write_uncoded_frame(ctx,0,NULL,AV_WRITE_UNCODED_FRAME_QUERY),"interleaved audio accepted");
        st->codecpar->format=AV_SAMPLE_FMT_S16P;
        must(d->write_uncoded_frame(ctx,0,NULL,AV_WRITE_UNCODED_FRAME_QUERY)==AVERROR(EINVAL),"planar rejected");
    }
    must(!locks,"unlocked after playback");
    printf("playback %d %d waits %d bytes %zu\n",mode,ret,waits,emitted);
    avformat_free_context(ctx);
}
int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    avdevice_register_all();
    if(!strcmp(argv[1],"paired")) {for(int i=0;i<5;i++){capture_case(i);playback_case(i);}}
    else {capture_case(5);capture_case(6);playback_case(5);playback_case(6);playback_case(7);}
    return 0;
}
