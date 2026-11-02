#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
typedef uint64_t W;
typedef struct Store {AVBufferRef *owner;int pitch;int shared;} Store;
static W now(void) {struct timespec ts;clock_gettime(CLOCK_MONOTONIC_RAW,&ts);return (W)ts.tv_sec*1000000000ull+ts.tv_nsec;}
#ifdef OBSERVE
extern bool __real_vive_cyuv_plane(W,W,W,W,W,W,W,W,W*,W*);
static W pair_calls, equal_pitch;
extern bool __real_vive_cyuv_disjoint(W,W,W,W,W,W,W);
bool __wrap_vive_cyuv_disjoint(W a,W aw,W p,W b,W bw,W q,W n){
    pair_calls++;equal_pitch+=p==q;
    return __real_vive_cyuv_disjoint(a,aw,p,b,bw,q,n);
}
static W bound_calls,gap_calls;
bool __wrap_vive_cyuv_plane(W extent,W first,W pitch,W width,W rows,W base,W packet,W bytes,W*lo,W*step) {
    bool ok=__real_vive_cyuv_plane(extent,first,pitch,width,rows,base,packet,bytes,lo,step);
    bound_calls++;if(ok && rows>1 && packet>=*lo && packet<*lo+(rows-1)*(*step)+width)gap_calls++;
    return ok;
}
#endif
static int get_frame(AVCodecContext *c,AVFrame *f,int flags) {
    Store *s=c->opaque;
    if(!s->shared)return avcodec_default_get_buffer2(c,f,flags);
    f->buf[0]=av_buffer_ref(s->owner);if(!f->buf[0])return AVERROR(ENOMEM);
    int planes=f->format==AV_PIX_FMT_YUV411P?3:1;
    for(int i=0;i<planes;i++){f->data[i]=s->owner->data+i*64;f->linesize[i]=s->pitch;}
    return 0;
}
static uint8_t* load(const char*path,size_t *size) {
    FILE *f=fopen(path,"rb");if(!f || fseek(f,0,SEEK_END))return NULL;
    long n=ftell(f);if(n<0)return NULL; rewind(f);
    uint8_t *v=av_malloc(n+AV_INPUT_BUFFER_PADDING_SIZE);if(!v || fread(v,1,n,f)!=(size_t)n)return NULL;
    memset(v+n,0,AV_INPUT_BUFFER_PADDING_SIZE);fclose(f);*size=n;return v;
}
int main(int argc,char**argv){
    if(argc!=10)return 1;
    const AVCodec *decoder=avcodec_find_decoder_by_name(argv[1]);if(!decoder)return 2;
    int w=atoi(argv[2]),h=atoi(argv[3]),shared=atoi(argv[4]),reps=atoi(argv[5]),proof=atoi(argv[6]);
    size_t n,expected;uint8_t *encoded=load(argv[7],&n),*gold=load(argv[8],&expected);
    if(!encoded || !gold || h<2)return 3;
    Store store={0};store.shared=shared;store.pitch=(n+3*64+AV_INPUT_BUFFER_PADDING_SIZE+63)&~63;
    size_t cap=(size_t)store.pitch*h+256;
    if(shared && !(store.owner=av_buffer_allocz(cap)))return 4;
    AVPacket *pkt=av_packet_alloc();AVFrame *frame=av_frame_alloc();AVCodecContext *c=avcodec_alloc_context3(decoder);
    if(!pkt||!frame||!c)return 5;
    if(shared){
        pkt->buf=av_buffer_ref(store.owner);if(!pkt->buf)return 6;
        pkt->size=n;pkt->data=store.owner->data+(h-2)*(size_t)store.pitch+3*64;
        memcpy(pkt->data,encoded,n+AV_INPUT_BUFFER_PADDING_SIZE);
    }else {
        if(av_new_packet(pkt,n)<0)return 6;
        memcpy(pkt->data,encoded,n);
    }
    c->width=w;c->height=h;c->thread_count=1;c->opaque=&store;c->get_buffer2=get_frame;
    if(avcodec_open2(c,decoder,NULL)<0)return 7;
    uint8_t *flat=av_malloc(expected);W total=0,verified=0;
    for(int i=-2;i<reps;i++){
        W begin=now();int send=avcodec_send_packet(c,pkt);int receive=send<0?send:avcodec_receive_frame(c,frame);
        W elapsed=now()-begin;if(send<0||receive<0){fprintf(stderr,"receive %d %d\n",send,receive);return 8;}
        if(i>=0)total+=elapsed;
        if(i<0||proof||i==reps-1){
            int got=av_image_copy_to_buffer(flat,expected,(const uint8_t* const*)frame->data,frame->linesize,frame->format,w,h,1);
            if(got!=(int)expected || memcmp(flat,gold,expected) || memcmp(pkt->data,encoded,n)){fprintf(stderr,"mismatch %d %zu\n",got,expected);return 9;}
            verified++;
        }
        av_frame_unref(frame);
    }
    if(strcmp(argv[9],"-")){FILE *out=fopen(argv[9],"wb");if(!out||fwrite(flat,1,expected,out)!=expected)return 10;fclose(out);}
    printf("%" PRIu64 " %d %" PRIu64 " %zu",total,reps,verified,expected);
#ifdef OBSERVE
    printf(" %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64,bound_calls,gap_calls,pair_calls,equal_pitch);
#endif
    printf("\n");
    av_free(flat);av_free(encoded);av_free(gold);av_packet_free(&pkt);av_frame_free(&frame);avcodec_free_context(&c);av_buffer_unref(&store.owner);
    return 0;
}
