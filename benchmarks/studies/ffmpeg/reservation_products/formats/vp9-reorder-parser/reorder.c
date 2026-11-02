#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/bsf.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct { int op; AVPacket *input; } Event;
typedef struct { Event *events; int count; } Tape;
typedef struct { uint64_t packets,bytes; } Counts;
static FILE *messages;

static void require(int result) {
    if (result<0) {char why[AV_ERROR_MAX_STRING_SIZE];av_strerror(result,why,sizeof(why));fprintf(stderr,"%s\n",why);exit(2);}
}
static void logger(void *ctx,int level,const char *format,va_list args) {
    if (messages && level<=AV_LOG_ERROR) vfprintf(messages,format,args);
}
static uint64_t take(FILE *f,int size) {
    uint8_t buf[8]={0};
    if (fread(buf,1,size,f)!=(size_t)size) exit(2);
    return AV_RL64(buf);
}
static void put(FILE *f,uint64_t x,int n) {
    uint8_t buf[8];AV_WL64(buf,x);
    if (fwrite(buf,1,n,f)!=(size_t)n) exit(2);
}
static Tape load(const char *path) {
    FILE *f=fopen(path,"rb");if (!f) exit(2);
    Tape tape={0};int op;
    while ((op=fgetc(f))!=EOF) {
        Event e={.op=op};
        if (op=='s') {
            int64_t pts=take(f,8),dts=take(f,8),duration=take(f,8);
            int flags=take(f,4),side_size=take(f,4),size=take(f,4);
            e.input=av_packet_alloc();require(av_new_packet(e.input,size));
            if (fread(e.input->data,1,size,f)!=(size_t)size) exit(2);
            e.input->pts=pts;e.input->dts=dts;e.input->duration=duration;e.input->flags=flags;
            e.input->pos=tape.count*37;e.input->stream_index=7;e.input->time_base=(AVRational){1,1000};
            if (side_size) {
                uint8_t *side=av_packet_new_side_data(e.input,AV_PKT_DATA_STRINGS_METADATA,side_size);
                if (!side || fread(side,1,side_size,f)!=(size_t)side_size) exit(2);
            }
        }
        tape.events=av_realloc_array(tape.events,tape.count+1,sizeof(e));
        tape.events[tape.count++]=e;
    }
    fclose(f);return tape;
}
static void record(FILE *f,const AVPacket *p) {
    put(f,p->pts,8);put(f,p->dts,8);put(f,p->duration,8);put(f,p->pos,8);
    put(f,p->flags,4);put(f,p->stream_index,4);put(f,p->time_base.num,4);put(f,p->time_base.den,4);
    put(f,p->size,4);put(f,p->side_data_elems,4);
    fwrite(p->data,1,p->size,f);
    for (int i=0;i<p->side_data_elems;i++) {
        put(f,p->side_data[i].type,4);put(f,p->side_data[i].size,4);
        fwrite(p->side_data[i].data,1,p->side_data[i].size,f);
    }
}
static Counts run(AVBSFContext *context,const Tape *t,AVPacket *packet,FILE *out) {
    Counts c={0};
    for (int i=0;i<t->count;i++) {
        Event e=t->events[i];int rc=0;
        if (e.op=='s') {require(av_packet_ref(packet,e.input));rc=av_bsf_send_packet(context,packet);}
        else if (e.op=='r') rc=av_bsf_receive_packet(context,packet);
        else if (e.op=='e') rc=av_bsf_send_packet(context,NULL);
        else if (e.op=='f') av_bsf_flush(context);
        else exit(2);
        if (out) {fputc(e.op,out);put(out,(uint32_t)rc,4);}
        if (e.op=='r' && rc==0) {
            c.packets++;c.bytes+=packet->size;
            if (out) record(out,packet);
        }
        av_packet_unref(packet);
    }
    return c;
}
static uint64_t now(void) {
    struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv) {
    if (argc!=5) return 2;
    Tape tape=load(argv[2]);
    const AVBitStreamFilter *filter=av_bsf_get_by_name("vp9_raw_reorder");
    AVBSFContext *ctx=NULL;require(av_bsf_alloc(filter,&ctx));
    ctx->par_in->codec_type=AVMEDIA_TYPE_VIDEO;ctx->par_in->codec_id=AV_CODEC_ID_VP9;
    ctx->time_base_in=(AVRational){1,1000};av_log_set_callback(logger);require(av_bsf_init(ctx));
    AVPacket *pkt=av_packet_alloc();
    if (!strcmp(argv[1],"record")) {
        FILE *out=fopen(argv[3],"wb");messages=fopen(argv[4],"wb");
        if (!out || !messages) exit(2);
        Counts c=run(ctx,&tape,pkt,out);fclose(out);fclose(messages);messages=NULL;
        printf("%d %"PRIu64" %"PRIu64"\n",tape.count,c.packets,c.bytes);
    } else if (!strcmp(argv[1],"clock")) {
        int repeats=atoi(argv[3]);run(ctx,&tape,pkt,NULL);Counts total={0};
        uint64_t start=now();
        for (int i=0;i<repeats;i++) {
            Counts c=run(ctx,&tape,pkt,NULL);total.packets+=c.packets;total.bytes+=c.bytes;
        }
        printf("%d %"PRIu64" %"PRIu64" %"PRIu64"\n",tape.count*repeats,total.packets,total.bytes,now()-start);
    } else return 2;
    av_bsf_free(&ctx);av_packet_free(&pkt);
    for (int i=0;i<tape.count;i++) av_packet_free(&tape.events[i].input);
    av_freep(&tape.events);
    return 0;
}
