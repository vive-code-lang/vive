/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/packet.h"
#include "libavutil/avassert.h"
#include "libavutil/container_fifo.h"
#include "libavutil/error.h"
#include "libavutil/frame.h"
#include "libavutil/mem.h"

typedef struct Item { int id, value; } Item;
typedef struct Events {
    AVContainerFifo *queue;
    int made, reset, freed, transferred;
    enum { NONE, IN_ALLOC, IN_TRANSFER, IN_RESET, IN_DISPOSAL, NESTED_DRAIN } action;
} Events;
enum { REFUSE = AV_CONTAINER_FIFO_FLAG_USER, STOP_GROWTH = REFUSE << 1 };

static void close_during(Events *e, int stage)
{
    if (e->action == stage) {
        e->action = NONE;
        av_container_fifo_free(&e->queue);
    }
}
static void *make_item(void *opaque)
{
    Events *e = opaque;
    Item *x = av_malloc(sizeof(*x));
    if (x) { x->id = ++e->made; x->value = -1; printf("A%d ", x->id); }
    close_during(e, IN_ALLOC);
    return x;
}
static void reset_item(void *opaque, void *obj)
{
    Events *e = opaque; Item *x = obj;
    printf("R%d=%d ",x->id,x->value); x->value=-1; e->reset++;
    close_during(e, IN_RESET);
    if (e->action == NESTED_DRAIN) {
        e->action = NONE;
        if (av_container_fifo_can_read(e->queue)) av_container_fifo_drain(e->queue,1);
    }
}
static void free_item(void *opaque, void *obj)
{
    Events *e=opaque; Item *x=obj;
    printf("F%d=%d ",x->id,x->value); e->freed++;
    close_during(e, IN_DISPOSAL);
    av_free(x);
}
static int transfer(void *opaque, void *dst, void *src, unsigned flags)
{
    Events *e=opaque; Item *d=dst,*s=src;
    printf("T%d<%d/%u ",d->id,s->id,flags); e->transferred++;
    close_during(e, IN_TRANSFER);
    if(flags&REFUSE)return AVERROR(EIO);
    d->value=s->value;
    if(!(flags&AV_CONTAINER_FIFO_FLAG_REF))s->value=-1;
    if(flags&STOP_GROWTH)av_max_alloc(1);
    return 17;
}
static void open_queue(Events *e)
{
    e->queue=av_container_fifo_alloc(e,make_item,reset_item,free_item,transfer,23);
    av_assert0(e->queue);
}
static void generic_queue(void)
{
    Events e={0};open_queue(&e);
    Item src={-1,13},dst={-2,-1},*peek=&dst;
    printf("empty=%d ",av_container_fifo_read(e.queue,&dst,0));
    int rc=av_container_fifo_peek(e.queue,(void**)&peek,99);
    printf("peek/error=%d/%d\n",rc,peek==&dst);
    av_assert0(!av_container_fifo_write(e.queue,&src,AV_CONTAINER_FIFO_FLAG_REF));
    src.value=34;rc=av_container_fifo_write(e.queue,&src,STOP_GROWTH);
    av_max_alloc(SIZE_MAX);printf("append/error=%d/%d/%zu\n",rc,src.value,av_container_fifo_can_read(e.queue));
    for (int i=0;i<9;i++) {
        src.value=90+i;
        rc=av_container_fifo_write(e.queue,&src,i&1?0:AV_CONTAINER_FIFO_FLAG_REF);
        printf("append=%d/%d\n",rc,src.value);
    }
    src.value=22;printf("write/refusal=%d\n",av_container_fifo_write(e.queue,&src,REFUSE));
    for(size_t i=0;i<av_container_fifo_can_read(e.queue);i++){
        av_assert0(!av_container_fifo_peek(e.queue,(void**)&peek,i));printf("peek%zu=%d/%d ",i,peek->id,peek->value);
    }
    putchar('\n');
    rc=av_container_fifo_read(e.queue,&dst,REFUSE);
    printf("read/refusal=%d/%d/%zu\n",rc,dst.value,av_container_fifo_can_read(e.queue));
    av_container_fifo_drain(e.queue,2);av_container_fifo_drain(e.queue,0);
    while(av_container_fifo_can_read(e.queue)) {
        rc=av_container_fifo_read(e.queue,&dst,AV_CONTAINER_FIFO_FLAG_REF);
        printf("read=%d/%d\n",rc,dst.value);
    }
    av_container_fifo_free(&e.queue);av_container_fifo_free(&e.queue);
    printf("events %d/%d/%d/%d\n",e.made,e.reset,e.freed,e.transferred);
}
static void real_containers(void)
{
    AVContainerFifo *frames=av_container_fifo_alloc_avframe(1234);
    AVContainerFifo *packets=av_container_fifo_alloc_avpacket(4321);
    AVFrame *f=av_frame_alloc(),*output=av_frame_alloc(),*peekf=NULL;
    AVPacket *p=av_packet_alloc(),*pkt=av_packet_alloc(),*peekp=NULL;
    for(int i=0;i<6;i++){
        unsigned flags=i%2?AV_CONTAINER_FIFO_FLAG_REF:0;
        av_frame_unref(f);f->format=AV_PIX_FMT_GRAY8;f->width=9;f->height=7;f->pts=100+i;
        av_assert0(av_frame_get_buffer(f,16)==0);f->data[0][0]=11+i;
        AVFrameSideData *side=av_frame_new_side_data(f,AV_FRAME_DATA_A53_CC,3);
        av_assert0(side); side->data[1]=30+i;
        av_assert0(!av_container_fifo_write(frames,f,flags));printf("frame source %d %d\n",i,!!f->buf[0]);
        av_packet_unref(p);av_assert0(!av_new_packet(p,4));memset(p->data,14+i,p->size);p->pts=200+i;
        av_assert0(av_packet_new_side_data(p,AV_PKT_DATA_ICC_PROFILE,1));
        av_assert0(!av_container_fifo_write(packets,p,flags));printf("packet source %d %d\n",i,!!p->buf);
    }
    av_container_fifo_drain(frames,1);av_container_fifo_drain(packets,1);
    while(av_container_fifo_can_read(frames)) {
        av_assert0(!av_container_fifo_peek(frames,(void**)&peekf,0));
        av_assert0(!av_container_fifo_peek(packets,(void**)&peekp,0));
        printf("peek %"PRId64"/%"PRId64" ",peekf->pts,peekp->pts);
        unsigned flags=peekf->pts%2?0:AV_CONTAINER_FIFO_FLAG_REF;
        av_assert0(!av_container_fifo_read(frames,output,flags));
        av_assert0(!av_container_fifo_read(packets,pkt,flags));
        printf("frame=%u/%u packet=%u/%d\n",output->data[0][0],output->side_data[0]->data[1],
               pkt->data[0],pkt->side_data_elems);
        av_frame_unref(output);av_packet_unref(pkt);
    }
    av_container_fifo_free(&frames);av_container_fifo_free(&packets);
    av_frame_free(&f);av_frame_free(&output);av_packet_free(&p);av_packet_free(&pkt);
}
static int reentrant(const char *mode)
{
    Events e={0};open_queue(&e); Item src={-1,44},dst={-2,-1};
    if(!strcmp(mode,"alloc")||!strcmp(mode,"write")){
        e.action=!strcmp(mode,"alloc")?IN_ALLOC:IN_TRANSFER;
        av_assert0(!av_container_fifo_write(e.queue,&src,0));
    }else{
        for(int i=0;i<3;i++)av_assert0(!av_container_fifo_write(e.queue,&src,AV_CONTAINER_FIFO_FLAG_REF));
        if(!strcmp(mode,"read")) {
            e.action=IN_TRANSFER;
            av_assert0(av_container_fifo_read(e.queue,&dst,0)==17);
        } else if(!strcmp(mode,"drain") || !strcmp(mode,"nested-drain")){
            e.action=!strcmp(mode,"drain")?IN_RESET:NESTED_DRAIN;
            av_container_fifo_drain(e.queue,3);
        } else if(!strcmp(mode,"free-reset")||!strcmp(mode,"free-object")){
            e.action=!strcmp(mode,"free-reset")?IN_RESET:IN_DISPOSAL;
            av_container_fifo_free(&e.queue);
        } else return 2;
    }
    if (!strcmp(mode,"nested-drain")) {
        av_assert0(!av_container_fifo_can_read(e.queue));
        av_container_fifo_free(&e.queue);
    }
    printf("\n%s closed=%d allocations=%d frees=%d resets=%d\n",mode,!e.queue,e.made,e.freed,e.reset);
    return e.queue!=NULL || e.made!=e.freed || e.action!=NONE;
}
int main(int argc, char **argv)
{
    if(argc==2)return reentrant(argv[1]);
    generic_queue();real_containers();
    for(int limit=1;limit<=320;limit++){
        Events e={0};av_max_alloc(limit);
        AVContainerFifo *q=av_container_fifo_alloc(&e,make_item,reset_item,free_item,transfer,0);
        av_max_alloc(SIZE_MAX);putchar(q?'1':'0');av_container_fifo_free(&q);
    }
    putchar('\n');return 0;
}
