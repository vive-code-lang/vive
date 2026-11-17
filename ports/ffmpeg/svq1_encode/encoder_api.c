/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/crc.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

static uint32_t checksum(const uint8_t *bytes, size_t size)
{ return av_crc(av_crc_get_table(AV_CRC_32_IEEE_LE), 0, bytes, size); }

static unsigned allocation_calls;
static int allocation(AVCodecContext *c, AVPacket *p, int flags)
{
    if (++allocation_calls == 3) return AVERROR(ENOMEM);
    return avcodec_default_get_encode_buffer(c,p,flags);
}

static void receive(AVCodecContext *c, AVPacket *p)
{
    int ret;
    while ((ret=avcodec_receive_packet(c,p))==0) {
        printf("pkt %d %08x %d %"PRId64" %"PRId64" %"PRId64, p->size,checksum(p->data,p->size),
               p->flags,p->pts,p->dts,p->duration);
        for (int j=0;j<p->side_data_elems;j++) {
            AVPacketSideData *s=p->side_data+j;
            printf(" side %d %zu %08x",s->type,s->size,checksum(s->data,s->size));
        }
        putchar('\n');av_packet_unref(p);
    }
    printf("receive %d\n",ret);
}

int main(int argc, char **argv)
{
    if(argc!=8)return 1;
    int w=atoi(argv[1]),h=atoi(argv[2]),gop=atoi(argv[3]),exact=atoi(argv[4]),fail=atoi(argv[6]),flip=atoi(argv[7]);
    const AVCodec *codec=avcodec_find_encoder(AV_CODEC_ID_SVQ1);
    AVCodecContext *c=avcodec_alloc_context3(codec);AVFrame *f=av_frame_alloc();AVPacket *p=av_packet_alloc();
    av_log_set_level(AV_LOG_QUIET);
    c->width=w;c->height=h;c->pix_fmt=AV_PIX_FMT_YUV410P;c->time_base=(AVRational){1,25};c->gop_size=gop;c->thread_count=1;
    if(exact)c->flags|=AV_CODEC_FLAG_BITEXACT;
    if(fail)c->get_encode_buffer=allocation;
    av_opt_set(c->priv_data,"motion-est",argv[5],0);
    int ret=avcodec_open2(c,codec,NULL);printf("open %d extra %d",ret,c->extradata_size);
    if(ret>=0)printf(" %08x",checksum(c->extradata,c->extradata_size));
    putchar('\n');
    if(ret>=0) {
        f->width=w;f->height=h;f->format=c->pix_fmt;
        if(av_frame_get_buffer(f,32)<0)return 2;
        for(int i=0;i<7;i++) {
            if(av_frame_make_writable(f)<0)return 3;
            for(int plane=0;plane<3;plane++) {
                int pw=plane?(w+3)/4:w, ph=plane?(h+3)/4:h;
                for(int y=0;y<ph;y++) for(int x=0;x<pw;x++)
                    f->data[plane][y*f->linesize[plane]+x]=(x+2*y+plane*34+((i%3)?i*5:0))&255;
                if(flip){f->data[plane]+=(ph-1)*f->linesize[plane];f->linesize[plane]=-f->linesize[plane];}
            }
            f->pts=i*3; f->duration=i+1; f->quality=(i%3==0?2:i%3==1?10:23)*FF_QP2LAMBDA;
            ret=avcodec_send_frame(c,f);printf("send %d %d\n",i,ret);receive(c,p);
            if(flip)for(int plane=0;plane<3;plane++) {
                int ph=plane?(h+3)/4:h;f->data[plane]+=(ph-1)*f->linesize[plane];f->linesize[plane]=-f->linesize[plane];
            }
        }
        ret=avcodec_send_frame(c,NULL);printf("drain %d allocations %u\n",ret,allocation_calls);receive(c,p);
    }
    av_packet_free(&p);av_frame_free(&f);avcodec_free_context(&c);return 0;
}
