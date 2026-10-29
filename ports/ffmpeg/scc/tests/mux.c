/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "scc_native_layout.h"
struct Writer { int calls, fail; AVFormatContext *format; };
static void state(const char *event,AVFormatContext *f){
    const SCCContext *s=f->priv_data;
    if(s)printf("%s prev=%d,%d,%d,%d inside=%d words=%d ",event,s->prev_h,s->prev_m,s->prev_s,s->prev_f,s->inside,s->n);
    else printf("%s released ",event);
}
static int write_data(void *opaque, const uint8_t *p, int n)
{
    struct Writer *w = opaque;
    state("during",w->format);
    printf("write %d %d ",++w->calls,n);
    for (int i=0;i<n;i++) printf("%02x",p[i]);
    if(w->calls==w->fail) { printf(" EIO\n"); return AVERROR(EIO); }
    putchar('\n');return n;
}
int main(int argc,char **argv)
{
    if(argc!=6)return 2;
    struct Writer w={0,atoi(argv[2])};int size=atoi(argv[1]),direct=atoi(argv[3]);int callback=!strcmp(argv[4],"registered");
    AVFormatContext *f=NULL;assert(avformat_alloc_output_context2(&f,NULL,"scc",NULL)>=0);
    w.format=f;
    AVIOContext *pb=avio_alloc_context(av_malloc(size),size,1,&w,NULL,write_data,NULL);assert(pb);pb->direct=direct;f->pb=pb;f->flags|=AVFMT_FLAG_CUSTOM_IO;
    AVStream *st=avformat_new_stream(f,NULL);assert(st);st->codecpar->codec_type=AVMEDIA_TYPE_SUBTITLE;st->codecpar->codec_id=AV_CODEC_ID_EIA_608;
    SCCContext *ctx=f->priv_data;assert(ctx);
    if(atoi(argv[5])){ctx->prev_h=7;ctx->prev_m=8;ctx->prev_s=9;ctx->prev_f=10;ctx->inside=1;ctx->n=7;}
    int ret=avformat_write_header(f,NULL);state("after-header",f);printf("header %d avio=%d tb=%d/%d\n",ret,pb->error,st->time_base.num,st->time_base.den);
    const uint8_t plain[]={0xfd,0x11,0x22,0xfc,0x80,0x80,0xfc,0x94,0x20,0xfc,0x81,0xaa,0xfd,0xff,0xff,0xfc,0x1f,0xc9,0xfc,0x88};
    const int64_t regular[]={0,0,0,33,33,33,3600033,3600033,3600066,7200000,7200000};
    const int64_t special[]={AV_NOPTS_VALUE,-1,-33,-999,-1000,-3600000,0,0,0,1,32,33,65,66,INT64_C(2147483648)*60000,INT64_MAX-1,INT64_MIN+1};
    const int64_t *times=callback?special:regular;unsigned count=callback?sizeof(special)/sizeof(*special):sizeof(regular)/sizeof(*regular);
    for(unsigned i=0;i<count&&ret>=0;i++){
        AVPacket *pkt=av_packet_alloc(),*held=av_packet_alloc();assert(pkt&&held);int bytes=(i%5==1)?2:(i%5==2?6:sizeof(plain));
        assert(av_new_packet(pkt,bytes)==0);memcpy(pkt->data,plain,bytes);pkt->stream_index=0;pkt->pts=times[i];pkt->dts=times[i];pkt->duration=1;
        assert(av_packet_ref(held,pkt)==0);
        ret=callback?ffofmt(f->oformat)->write_packet(f,pkt):av_write_frame(f,pkt);
        state("after-packet",f);printf("packet %u ret=%d io=%d retained=%"PRId64" bytes=%d\n",i,ret,pb->error,held->pts,held->size);
        av_packet_free(&pkt);assert(!memcmp(held->data,plain,bytes));av_packet_free(&held);
    }
    int trailer=ret>=0?av_write_trailer(f):ret;avio_flush(pb);state("after-trailer",f);printf("trailer %d final calls=%d pos=%"PRId64" error=%d\n",trailer,w.calls,avio_tell(pb),pb->error);
    avformat_free_context(f);av_freep(&pb->buffer);avio_context_free(&pb);return 0;
}
