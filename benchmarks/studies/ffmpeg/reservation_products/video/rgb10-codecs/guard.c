/* Reach both registered callbacks with one AVBuffer ending at a protected page. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/avcodec.h"
#include "libavutil/buffer.h"

enum { PLANE, PACKET };
typedef struct Probe { int mode, cut, width, freed; size_t page; } Probe;
typedef struct Region { Probe *p; unsigned char *mapping; } Region;
static void unmap_region(void *opaque, uint8_t *data)
{
    Region *region = opaque;
    unsigned char *mapping = region->mapping;
    region->p->freed++;
    munmap(mapping, 2 * region->p->page);
    free(region);
}
static AVBufferRef *last_bytes(Probe *p, unsigned bytes)
{
    Region *region = malloc(sizeof(*region));
    region->p = p;
    region->mapping = mmap(NULL, 2*p->page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (region->mapping == MAP_FAILED || mprotect(region->mapping+p->page,p->page,PROT_NONE)) abort();
    uint8_t *start=region->mapping+p->page-bytes;
    memset(start,0x3d,bytes);
    return av_buffer_create(start,bytes,unmap_region,region,0);
}
static void planes(Probe *p, AVFrame *frame)
{
    for (int c=0;c<3;c++) {
        unsigned n=2*p->width;
        if (c==2 && p->mode==PLANE) n-=p->cut;
        frame->buf[c]=last_bytes(p,n);
        frame->data[c]=frame->buf[c]->data;
        frame->linesize[c]=2*p->width;
    }
}
static int output_frame(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    planes(ctx->opaque,frame);
    return 0;
}
static int output_packet(AVCodecContext *ctx, AVPacket *packet, int flags)
{
    Probe *p=ctx->opaque;
    unsigned cap=packet->size+AV_INPUT_BUFFER_PADDING_SIZE-(p->mode==PACKET?p->cut:0);
    packet->buf=last_bytes(p,cap);
    packet->data=packet->buf->data;
    return 0;
}
int main(int argc,char **argv)
{
    if (argc!=5) return 2;
    int enc=atoi(argv[1]), kind=atoi(argv[2]);
    Probe p={.mode=atoi(argv[3]),.cut=atoi(argv[4]),.width=64,.page=(size_t)sysconf(_SC_PAGESIZE)};
    const enum AVCodecID ids[]={AV_CODEC_ID_R210,AV_CODEC_ID_R10K,AV_CODEC_ID_AVRP};
    const AVCodec *codec=enc?avcodec_find_encoder(ids[kind]):avcodec_find_decoder(ids[kind]);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    ctx->width = p.width; ctx->height = 1; ctx->thread_count=1; ctx->opaque=&p;
    ctx->pix_fmt=AV_PIX_FMT_GBRP10;
    ctx->time_base=(AVRational){1,25};
    ctx->get_buffer2=output_frame;ctx->get_encode_buffer=output_packet;
    if (avcodec_open2(ctx,codec,NULL)<0) return 3;
    AVFrame *frame=av_frame_alloc(); AVPacket *packet=av_packet_alloc();
    int sent,got;
    setbuf(stdout,NULL);
    puts("open");
    if (enc) {
        frame->width=p.width;frame->height=1;frame->format=ctx->pix_fmt;frame->pts=72;
        planes(&p,frame);sent=avcodec_send_frame(ctx,frame);av_frame_unref(frame);
        got=avcodec_receive_packet(ctx,packet);
    } else {
        packet->size=4*p.width;
        unsigned cap=p.mode==PACKET && p.cut ? packet->size-p.cut : packet->size+AV_INPUT_BUFFER_PADDING_SIZE;
        packet->buf=last_bytes(&p,cap);packet->data=packet->buf->data;packet->pts=72;
        sent=avcodec_send_packet(ctx,packet);av_packet_unref(packet);
        got=avcodec_receive_frame(ctx,frame);
    }
    printf("send %d receive %d pts %lld\n",sent,got,(long long)(enc?packet->pts:frame->pts));
    avcodec_free_context(&ctx);av_packet_free(&packet);av_frame_free(&frame);
    printf("released %d\n",p.freed);
    return 0;
}
