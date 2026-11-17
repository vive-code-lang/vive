/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/defs.h"
#include "libavcodec/packet.h"
#include "libavcodec/packet_internal.h"
#include "libavutil/avassert.h"
#include "libavutil/avutil.h"
#include "libavutil/error.h"
#include "libavutil/container_fifo.h"
#include "libavutil/mem.h"

static void bytes(const uint8_t *data, size_t length)
{
    for (size_t i = 0; i < length; i++) printf("%02x", data[i]);
}
static void snapshot(const char *label, const AVPacket *p)
{
    printf("%s size=%d ref=%d offset=%td capacity=%zu pts=%"PRId64" dts=%"PRId64
           " dur=%"PRId64" pos=%"PRId64" time=%d/%d stream=%d flags=%d opaque=%d owns=%d sides=%d ",
           label, p->size, p->buf ? av_buffer_get_ref_count(p->buf) : 0,
           p->buf && p->data ? p->data - p->buf->data : 0, p->buf ? p->buf->size : 0, p->pts, p->dts,
           p->duration, p->pos, p->time_base.num, p->time_base.den, p->stream_index, p->flags,
           p->opaque != NULL, !!p->opaque_ref, p->side_data_elems);
    if (p->data) bytes(p->data, p->size);
    for (int i = 0; i < p->side_data_elems; i++) {
        printf("|%d/%zu=", p->side_data[i].type, p->side_data[i].size);
        bytes(p->side_data[i].data, p->side_data[i].size);
    }
    putchar('\n');
}
static int zero_padding(const uint8_t *data, size_t len)
{
    for (size_t i = 0; i < AV_INPUT_BUFFER_PADDING_SIZE; i++) if (data[len+i]) return 0;
    return 1;
}
static void payloads(void)
{
    static uint8_t input[113 + AV_INPUT_BUFFER_PADDING_SIZE];
    for (size_t i = 0; i < 113; i++) input[i] = i * 17 + 5;
    AVPacket *src = av_packet_alloc(), *dst = av_packet_alloc();
    av_assert0(src && dst);
    snapshot("initial", src);
#if FF_API_INIT_PACKET
    src->data = input; src->size = 13;
    av_init_packet(src);
    snapshot("deprecated-init",src);
#endif
    src->data = input + 5; src->size = 39;
    src->pts = 712; src->dts = -97; src->pos = 87; src->duration = 31;
    src->flags = 5; src->stream_index = 2; src->opaque = input; src->time_base = (AVRational){7,23};
    src->opaque_ref = av_buffer_alloc(11);
    uint8_t *sd = av_packet_new_side_data(src, AV_PKT_DATA_ICC_PROFILE, 7);
    for (int i = 0; i < 7; i++) sd[i] = 70 + i;
    printf("new-side-padding %d\n", zero_padding(sd,7));
    av_assert0(av_packet_ref(dst,src) == 0);
    snapshot("original-borrow",src); snapshot("copied-borrow",dst);
    printf("independent %d %d opaque %d\n",src->data != dst->data,sd != dst->side_data[0].data,av_buffer_get_ref_count(src->opaque_ref));
    av_packet_unref(dst);
    av_assert0(av_packet_make_refcounted(src) == 0);
    printf("padding/refcounted %d\n",zero_padding(src->data,39));
    src->data += 3; src->size -= 3;
    AVPacket *clone = av_packet_clone(src); av_assert0(clone);
    snapshot("sliced-shared",clone);
    av_assert0(av_packet_make_writable(clone) == 0);
    clone->data[0] ^= 255; clone->side_data[0].data[0] ^= 127;
    snapshot("cow",clone); snapshot("source-after-cow",src);
    av_packet_move_ref(dst,clone); snapshot("moved",dst); snapshot("vacated",clone);
    av_packet_free(&clone);
    av_packet_unref(src);
    av_assert0(av_packet_copy_props(src, dst)==0); snapshot("only-properties",src);
    av_packet_free(&src); av_packet_free(&dst);
    av_packet_free(NULL); av_packet_free(&src);

    for (int mode=0; mode<4; mode++) {
        AVPacket *p = av_packet_alloc(), *shared = NULL;
        if (mode == 0) { p->data=input; p->size=23; }
        else {
            av_assert0(av_new_packet(p,55)==0);
            memcpy(p->data,input,55);
            if (mode==1) { p->data+=7; p->size=23; }
            if (mode==2) shared=av_packet_clone(p);
            if (mode==3) { p->data=NULL; p->size=0; }
        }
        for (int i=0; i<4; i++) {
            int n=(int[]){0,3,21,97}[i], old=p->size;
            int status=av_grow_packet(p,n);
            printf("grow %d/%d %d %d\n",mode,n,status,zero_padding(p->data,p->size));
            av_assert0(!status);
            for (int j=old;j<p->size;j++) p->data[j]=(uint8_t)(56+i+j);
            snapshot("grown",p);
        }
        av_shrink_packet(p,9);
        printf("shrink pad=%d grow-errors=%d/%d\n",zero_padding(p->data,9),av_grow_packet(p,-4),av_grow_packet(p,INT_MAX));
        snapshot("shrunken",p); av_packet_free(&shared); av_packet_free(&p);
    }
    AVPacket *p=av_packet_alloc();
    printf("invalid-new %d/%d\n",av_new_packet(p,-2),av_new_packet(p,INT_MAX-AV_INPUT_BUFFER_PADDING_SIZE));
    uint8_t *owned=av_mallocz(12+AV_INPUT_BUFFER_PADDING_SIZE);memcpy(owned,input,12);
    av_assert0(av_packet_from_data(p,owned,12)==0);snapshot("adopted",p);
    av_packet_free(&p);
}
static void side_arrays(void)
{
    AVPacket *p=av_packet_alloc();
    AVPacketSideData *array=NULL;
    int count=0;
    for (int i=-1; i<=AV_PKT_DATA_NB; i++) {
        const char *name=av_packet_side_data_name(i);
        printf("name %d %s\n",i,name?name:"-");
    }
    for (int i=0; i<AV_PKT_DATA_NB; i++) {
        uint8_t *memory=av_mallocz(4+AV_INPUT_BUFFER_PADDING_SIZE);
        memory[1]=(uint8_t)i;
        av_assert0(!av_packet_add_side_data(p,i,memory,4));
        AVPacketSideData *item=av_packet_side_data_new(&array,&count,i,i%6,55);
        av_assert0(item && zero_padding(item->data,item->size));
        memset(item->data,i,item->size);
    }
    uint8_t *extra=av_malloc(1);
    int status=av_packet_add_side_data(p,(enum AVPacketSideDataType)(AV_PKT_DATA_NB+1),extra,1);
    printf("full %d %d/%d\n",status,p->side_data_elems,count);
    if(status<0)av_free(extra);
    for(int i=0;i<AV_PKT_DATA_NB;i+=3) {
        uint8_t *rep=av_malloc(3); memset(rep,100+i,3);
        av_assert0(av_packet_side_data_add(&array,&count,i,rep,3,1));
        av_packet_side_data_remove(array,&count,(i+3)%AV_PKT_DATA_NB);
        size_t n=SIZE_MAX;uint8_t *found=av_packet_get_side_data(p,i,&n);
        printf("lookup %d %zu %u shrink= %d",i,n,found[1],av_packet_shrink_side_data(p,i,2));
        const AVPacketSideData *result=av_packet_side_data_get(array,count,i);
        printf(" array %d\n",result!=NULL);
    }
    printf("shrink-fail %d/%d\n",av_packet_shrink_side_data(p,AV_PKT_DATA_PALETTE,800),
           av_packet_shrink_side_data(p,(enum AVPacketSideDataType)-1,0));
    printf("too-large %d/%d\n",av_packet_new_side_data(p,AV_PKT_DATA_PALETTE,SIZE_MAX)==NULL,
           !av_packet_side_data_new(&array,&count,AV_PKT_DATA_PALETTE,SIZE_MAX,0));
    printf("short-prft %d\n",ff_side_data_set_prft(p,162));
    av_packet_free_side_data(p);
    av_assert0(ff_side_data_set_prft(p,-996)==0 && ff_side_data_set_prft(p,1230098)==0);
    AVProducerReferenceTime *t=(void*)av_packet_get_side_data(p,AV_PKT_DATA_PRFT,NULL);
    printf("prft %"PRId64" %d survivors",t->wallclock,t->flags);
    for(int i=0;i<count;i++){ printf(" %d:",array[i].type);bytes(array[i].data,array[i].size); }
    putchar('\n');
    av_packet_side_data_free(&array,&count);
    printf("cleared array=%d count=%d\n",array==NULL,count);
    av_packet_free(&p);
}
static void dictionaries(void)
{
    static const uint8_t cases[][16]={{'a',0,'b',0,'q',0,'r',0},{'a',0,0},{'a',0,'b',0,0},
                                       {0,0},{'w','x'},{'o',0,'v',0,'z',0},{'v',0,'z','x',0}};
    const size_t lens[]={8,3,5,2,2,6,5};
    size_t n=44; av_assert0(!av_packet_pack_dictionary(NULL,&n)&&!n);
    for(int i=0;i<7;i++){
        AVDictionary *d=NULL;av_dict_set(&d,"seed","",0);
        int rc=av_packet_unpack_dictionary(cases[i],lens[i],&d);
        uint8_t *packed=av_packet_pack_dictionary(d,&n);printf("dict %d %d %zu ",i,rc,n);bytes(packed,n);putchar('\n');
        av_free(packed);av_dict_free(&d);
    }
    printf("null dict %d/%d\n",av_packet_unpack_dictionary(NULL,99,NULL),av_packet_unpack_dictionary(cases[0],0,NULL));
}
static int good_copy(AVPacket *d, const AVPacket *s) { int rc=av_packet_ref(d,s); return rc?rc:13; }
static int refuse_copy(AVPacket *d, const AVPacket *s) { return AVERROR(EIO); }
static void queues(void)
{
    PacketList queue={0};AVPacket *p=av_packet_alloc(),*out=av_packet_alloc();
    AVContainerFifo *fifo=av_container_fifo_alloc_avpacket(457);
    printf("empty %d\n",avpriv_packet_list_get(&queue,out));
    for(int i=0;i<7;i++){
        av_packet_unref(p); av_assert0(av_new_packet(p,1)==0);
        p->data[0]=i;p->pts=i;
        int rc=avpriv_packet_list_put(&queue,p,i%2?good_copy:NULL,i%3==0?FF_PACKETLIST_FLAG_PREPEND:0);
        printf("put %d %d source=%d\n",i,rc,!!p->data);
    }
    printf("refused %d\n",avpriv_packet_list_put(&queue,p,refuse_copy,0));
    while(avpriv_packet_list_get(&queue,out)==0) {
        unsigned flag=out->pts%2?AV_CONTAINER_FIFO_FLAG_REF:0;
        int rc=av_container_fifo_write(fifo,out,flag|AV_CONTAINER_FIFO_FLAG_USER);
        printf("queued %d %d\n",rc,!!out->data);
        av_packet_unref(out);
    }
    for(size_t i=0;i<av_container_fifo_can_read(fifo);i++){
        AVPacket *peek=NULL;av_assert0(!av_container_fifo_peek(fifo,(void**)&peek,i));printf("peek %zu %d\n",i,*peek->data);
    }
    av_container_fifo_drain(fifo,1);
    while(av_container_fifo_can_read(fifo)) {
        av_assert0(av_container_fifo_read(fifo,out,AV_CONTAINER_FIFO_FLAG_REF)==0);
        snapshot("fifo",out); av_packet_unref(out);
    }
    av_container_fifo_free(&fifo);avpriv_packet_list_free(&queue);av_packet_free(&p);av_packet_free(&out);
}
static void failures(void)
{
    AVPacket *src=av_packet_alloc(), *dst=av_packet_alloc();
    uint8_t bytes[80]={8};src->data=bytes;src->size=5;
    av_packet_new_side_data(src,AV_PKT_DATA_NEW_EXTRADATA,5); src->opaque_ref=av_buffer_alloc(4);
    av_max_alloc(1);
    int ref=av_packet_ref(dst,src), own=av_packet_make_refcounted(src), w=av_packet_make_writable(src);
    int grow=av_grow_packet(src,10);
    printf("oom ref=%d own=%d writable=%d grow=%d new=%d side=%d clone=%d\n",ref,own,w,grow,
           av_new_packet(dst,2),!av_packet_new_side_data(src,AV_PKT_DATA_ICC_PROFILE,12),!av_packet_clone(src));
    av_max_alloc(SIZE_MAX);snapshot("oom-src",src);snapshot("oom-dst",dst);
    av_packet_free(&src);av_packet_free(&dst);

    AVPacket *sliced=av_packet_alloc();
    av_assert0(av_new_packet(sliced,25)==0);
    AVPacket *held=av_packet_clone(sliced);
    sliced->data=NULL;sliced->size=0;
    av_max_alloc(1);
    int grow_null=av_grow_packet(sliced,40);
    av_max_alloc(SIZE_MAX);
    printf("oom-null %d reset=%d refs=%d\n",grow_null,!sliced->data,av_buffer_get_ref_count(held->buf));
    av_packet_free(&held);av_packet_free(&sliced);
}
int main(void)
{
    payloads();side_arrays();dictionaries();queues();failures();
    AVPacket *p=av_packet_alloc();
    int64_t t[]={AV_NOPTS_VALUE,-975,0,17,934567016};
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        p->pts=t[i];p->dts=t[j];p->duration=t[(i+j)%5];
        av_packet_rescale_ts(p,(AVRational){30000,1001},(AVRational){1,27});
        printf("stamp %"PRId64"/%"PRId64"/%"PRId64"\n",p->pts,p->dts,p->duration);
    }
    av_packet_free(&p);return 0;
}
