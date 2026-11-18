/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* These symbols service every sndio operation before any system backend can run. */
#include <sndio.h>
#include "libavdevice/avdevice.h"
#include "libavformat/demux.h"
#include "libavformat/mux.h"
#include "libavutil/opt.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { RATE=48000, CH=2, FRAME=16 };
static int marker,opened,closed,mode,fail,reads,partial,eof,bye,endian;
static struct sio_hdl *const fake=(void *)&marker;
static struct sio_par requested;
static void (*move_callback)(void *,int);
static void *move_opaque;
static uint8_t sink[128];
static size_t sink_bytes;
static void require(int b,const char *why) { if(!b) { fprintf(stderr,"virtual sndio: %s\n",why);exit(1); } }
struct sio_hdl *sio_open(const char *str,unsigned which,int nbio)
{
    require(!strcmp(str,"vive-generated-sndio") && !nbio,"synthetic endpoint");
    if(fail==1)return NULL;
    opened++;mode=which;eof=bye=0;return fake;
}
void sio_close(struct sio_hdl *handle) { require(handle==fake,"close endpoint");closed++; }
void sio_initpar(struct sio_par *par) { memset(par,0,sizeof(*par)); }
int sio_setpar(struct sio_hdl *handle,struct sio_par *par)
{
    require(handle==fake && par->rate==RATE && par->bits==16 && par->sig==1 &&
        (mode==SIO_PLAY?par->pchan:par->rchan)==CH,"PCM settings");
    requested=*par;return fail!=2;
}
int sio_getpar(struct sio_hdl *handle,struct sio_par *par)
{
    *par=requested;par->round=fail==6?0:4;par->le=endian;par->bps=2;
    if(fail==4)par->rate=16000;
    return fail!=3;
}
void sio_onmove(struct sio_hdl *handle,void (*cb)(void *,int),void *opaque)
{
    move_callback=cb;move_opaque=opaque;
}
int sio_start(struct sio_hdl *handle) { return fail!=5; }
size_t sio_read(struct sio_hdl *handle,void *data,size_t length)
{
    require(handle==fake && length==FRAME && mode==SIO_REC,"read capacity");
    if(reads>=2){eof=1;return 0;}
    move_callback(move_opaque,reads==0?3:-2);
    for(int i=0;i<7;i++)((uint8_t*)data)[i]=reads*9+i*3+2;
    reads++;return 7;
}
size_t sio_write(struct sio_hdl *handle,const void *data,size_t n)
{
    require(handle==fake && mode==SIO_PLAY,"write endpoint");
    if(bye){eof=1;return 0;}
    if(partial && n>3)n=3;
    require(sink_bytes+n<=sizeof(sink),"generated audio sink");
    memcpy(sink+sink_bytes,data,n);sink_bytes+=n;return n;
}
int sio_eof(struct sio_hdl *handle) { return eof; }
int64_t __wrap_av_gettime(void) { return 1234567; }

static void capture(int wanted,int order)
{
    const FFInputFormat *d=ffifmt(av_find_input_format("sndio"));
    require(d!=NULL,"sndio input registered");
    AVFormatContext *s=avformat_alloc_context();s->iformat=&d->p;s->url=av_strdup("vive-generated-sndio");
    s->priv_data=av_mallocz(d->priv_data_size);*(const AVClass**)s->priv_data=d->p.priv_class;
    av_opt_set_defaults(s->priv_data);
    reads=0;endian=order;
    int rc=d->read_header(s);
    require(rc==wanted,"capture negotiation status");
    if(!rc) {
        AVStream *st=s->streams[0];
        require(st->codecpar->codec_id==(order?AV_CODEC_ID_PCM_S16LE:AV_CODEC_ID_PCM_S16BE),"negotiated byte order");
        for(int i=0;i<3;i++) {
            AVPacket *pkt=av_packet_alloc();rc=d->read_packet(s,pkt);
            if(i==2)require(rc==AVERROR_EOF && !pkt->size,"zero and EOF");
            else {
                int64_t pts=i==0?1234505:1234582;
                require(!rc && pkt->pts==pts && pkt->size==7 && pkt->data[4]==i*9+14,"hardware delay and bytes");
                printf("record %d pts %lld\n",order,(long long)pkt->pts);
            }
            av_packet_free(&pkt);
        }
        d->read_close(s);
    } else printf("negotiation %d %d\n",fail,rc);
    avformat_free_context(s);
    require(opened==closed,"capture lifetime");
}
static void playback(int shorts,int failure)
{
    AVFormatContext *s=NULL;require(!avformat_alloc_output_context2(&s,NULL,"sndio","vive-generated-sndio"),"output registered");
    AVCodecParameters *p=avformat_new_stream(s,NULL)->codecpar;
    p->sample_rate=RATE;p->ch_layout.nb_channels=2;
    const FFOutputFormat *d=ffofmt(s->oformat);
    fail=0;partial=shorts;sink_bytes=0;
    require(!d->write_header(s),"output opened");
    uint8_t bytes[37];for(unsigned i=0;i<sizeof(bytes);i++)bytes[i]=3+i*13;
    AVPacket pkt={.data=bytes,.size=5};
    require(!d->write_packet(s,&pkt),"buffer initial fragment");
    pkt.data=bytes+5;pkt.size=32;require(!d->write_packet(s,&pkt),"two full blocks");
    bye=failure;
    int code=d->write_trailer(s);
    require(code==(failure ? AVERROR(EIO) : 0) && sink_bytes==(failure?32:37) && !memcmp(sink,bytes,sink_bytes),
            "delivered bytes, partial writes and trailer");
    require(opened==closed,"output lifetime");
    avformat_free_context(s);
    printf("playback %zu %d\n",sink_bytes,code);
}
int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    avdevice_register_all();
    if(!strcmp(argv[1],"paired")) {
        capture(0,0);capture(0,1);
        for(fail=1;fail<=5;fail++)capture(AVERROR(EIO),1);
        playback(0,0);
    } else {
        fail=6;capture(AVERROR(EIO),1);
        playback(1,0);playback(1,1);
    }
    return 0;
}
