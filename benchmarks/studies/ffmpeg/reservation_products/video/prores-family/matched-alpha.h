/* Independent C oracle. Read the exact slice and stage all samples before writing any frame byte. */
#include "libavutil/buffer_internal.h"
#include "libavutil/imgutils.h"
typedef struct AlphaCursor { const uint8_t *p; unsigned size, bit; } AlphaCursor;
static int alpha_take(AlphaCursor *s, unsigned width, unsigned *value) {
    if(width>s->size-s->bit)return AVERROR_INVALIDDATA;
    unsigned v=0;
    for(unsigned j=0;j<width;j++,s->bit++)v=(v<<1)|((s->p[s->bit/8]>>(7-s->bit%8))&1);
    *value=v;return 0;
}
static int alpha_stream(AlphaCursor *c,uint16_t *out,int samples,unsigned bits,unsigned precision){
    unsigned left=samples, mask=(1u<<bits)-1, prev=mask;
    while(left){
        unsigned type,k,rep,word;
        if(alpha_take(c,1,&type)<0||alpha_take(c,type?bits:bits==8?4:7,&k)<0)return AVERROR_INVALIDDATA;
        if(!type){unsigned n=(k>>1)+1;k=k&1?-n:n;}
        prev=(prev+k)&mask;
        word=bits==16?prev>>(16-precision):(prev<<(precision-8))|(prev>>(16-precision));
        word^=R54_ALPHA_CONTROL;
        *out++=word;
        if(!--left)break;
        if(alpha_take(c,1,&type)<0)return AVERROR_INVALIDDATA;
        if(type)continue;
        if(alpha_take(c,4,&rep)<0||(!rep&&alpha_take(c,11,&rep)<0))return AVERROR_INVALIDDATA;
        rep=FFMIN(left,rep);left-=rep;
        for(unsigned j=0;j<rep;j++)*out++=word;
    }
    return 0;
}
typedef struct AlphaRows { uintptr_t low,top; uint64_t stride,width,rows; } AlphaRows;
static int alpha_rows(const AVFrame *f,int p,int writable,AlphaRows *a) {
    int width=av_image_get_linesize(f->format,f->width,p),h=f->height;
    if(width<=0||h<=0||!f->data[p]||!f->buf[0])return 0;
    a->top=(uintptr_t)f->data[p];a->stride=FFABS((int64_t)f->linesize[p]);a->width=width;a->rows=h;
    if(h>1&&a->stride<(unsigned)width)return 0;
    uint64_t tail=(h-1)*a->stride;
    if(f->linesize[p]<0&&a->top<tail)return 0;
    a->low=a->top-(f->linesize[p]<0?tail:0);
    for(int i=0;i<AV_NUM_DATA_POINTERS+f->nb_extended_buf;i++){
        const AVBufferRef *b=i<AV_NUM_DATA_POINTERS?f->buf[i]:f->extended_buf[i-AV_NUM_DATA_POINTERS];
        if(!b||(writable&&(b->buffer->flags&AV_BUFFER_FLAG_READONLY)))continue;
        uintptr_t base=(uintptr_t)b->data;if(a->low<base)continue;
        uint64_t off=a->low-base;
        if(off<=b->size&&tail<=b->size-off&&a->width<=b->size-off-tail)return 1;
    }
    return 0;
}
static int alpha_disjoint(AlphaRows a,AlphaRows b){
    uintptr_t endA=a.low+(a.rows-1)*a.stride+a.width,endB=b.low+(b.rows-1)*b.stride+b.width;
    if(endA<=b.low||endB<=a.low)return 1;
    for(unsigned i=0,j=0;i<a.rows&&j<b.rows;){
        uintptr_t x=a.low+i*a.stride,y=b.low+j*b.stride;
        if(x+a.width<=y)i++;else if(y+b.width<=x)j++;else return 0;
    }
    return 1;
}
static int prores_alpha_slice(AVCodecContext *avctx,const AVPacket *pkt,const SliceContext *slice,const uint8_t *p,int size) {
    ProresContext *ctx=avctx->priv_data;AVFrame *frame=ctx->frame;
    uint16_t staged[2048];unsigned m=slice->mb_count;AlphaRows alpha,color;
    uintptr_t source=(uintptr_t)pkt->data,here=(uintptr_t)p;
    if(!m||m>8||size<=0||here<source||here-source>(size_t)pkt->size||
       (size_t)size>(size_t)pkt->size-(here-source)||!alpha_rows(frame,3,1,&alpha)||
       !alpha_disjoint(alpha,(AlphaRows){.low=source,.width=pkt->size,.rows=1}))return AVERROR_INVALIDDATA;
    for(int j=0;j<3;j++) if(!alpha_rows(frame,j,0,&color)||!alpha_disjoint(alpha,color))return AVERROR_INVALIDDATA;
    AlphaCursor cursor={p,(unsigned)size*8,0};
    unsigned step=ctx->frame_type?2:1;
    unsigned y=slice->mb_y*16*step+(ctx->frame_type?(ctx->first_field^!!(frame->flags&AV_FRAME_FLAG_TOP_FIELD_FIRST)):0);
    unsigned x=slice->mb_x*16;
    if(x>=(unsigned)frame->width)return 0;
    unsigned width=FFMIN(m*16,frame->width-x);
    unsigned rows=y<(unsigned)frame->height?FFMIN(16u,1+((unsigned)frame->height-1-y)/step):0;
    unsigned needed=rows?(rows-1)*m*16+width:0;
    if(alpha_stream(&cursor,staged,needed,ctx->alpha_info==2?16:8,avctx->bits_per_raw_sample)<0)return AVERROR_INVALIDDATA;
    for(unsigned i=0;i<rows;i++,y+=step)
        memcpy(frame->data[3]+(ptrdiff_t)y*frame->linesize[3]+2*x,staged+i*m*16,2*width);
    return 0;
}
