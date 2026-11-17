/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/internal.h"
#include "stock_context.h"

enum { WIDTH=4, HEIGHT=4, MSTRIDE=WIDTH+1, PITCH=4*WIDTH, VECTORS=4*HEIGHT*PITCH };
typedef struct FrameData {
    int16_t mv[2][VECTORS][2];
    uint32_t mb_type[MSTRIDE*HEIGHT], map[MSTRIDE*(HEIGHT+1)];
    int8_t ring[16*MSTRIDE];
} FrameData;

typedef struct Call { int action, a, b, c, d; } Call;
typedef struct Receipt { int count; Call events[32]; char log[1024]; } Receipt;
static SVQ3Context ctx[2];
static FrameData data[2];
static Receipt receipt[2];
static unsigned side;
static int refused_motion, refused_coefficient, ncoeff, nmotion;

static void record(int kind, int a, int b, int c, int d)
{
    Receipt *r=&receipt[side];
    r->events[r->count++]=(Call){kind,a,b,c,d};
}
static void capture_log(void *avctx, int level, const char *fmt, va_list args)
{
    Receipt *r=&receipt[side];
    size_t used=strlen(r->log);
    if(level<=AV_LOG_ERROR) vsnprintf(r->log+used,sizeof(r->log)-used,fmt,args);
}
static void svq3_mc_dir_part(SVQ3Context *s, int x, int y, int w, int h, int mx, int my, int phase,
                             int third, int dir, int avg)
{
    record(0,x,y,w+h,dir+2*avg+4*(mx+my+phase+third));
}
static int svq3_mc_dir(SVQ3Context *s, int size, int mode, int dir, int avg)
{
    record(1,size,mode,dir,avg);
    return ++nmotion==refused_motion ? -7 : 0;
}
static int svq3_decode_block(GetBitContext *gb, int16_t *dst, int first, const int kind)
{
    SVQ3Context *s=&ctx[side];
    int slot=dst==s->mb_luma_dc[0] ? 48 : (int)((dst-s->mb)/16);
    record(2,slot,first,kind,dst[first]);
    dst[first]=(int16_t)(dst[first]+slot+kind+1);
    return ++ncoeff==refused_coefficient ? -3 : 0;
}

#define svq3_decode_mb original_mb
#include "stock_macroblock.h"
#undef svq3_decode_mb
#include "svq3_macroblock_adapter.h"

static uint32_t random_word(void)
{
    static uint32_t state=0x66177342;
    state^=state<<13; state^=state>>17; state^=state<<5;
    return state;
}
static void put_bit(uint8_t *p,int *at,int b)
{
    p[*at/8] |= (b&1)<<(7-(*at&7)); ++*at;
}
static void put_code(uint8_t *p,int *at,unsigned value)
{
    unsigned v=value+1;
    int pos=31-__builtin_clz(v);
    while(pos) { put_bit(p,at,0); put_bit(p,at,v>>--pos); }
    put_bit(p,at,1);
}

static void bind(SVQ3Context *s, FrameData *d, uint32_t *next_types)
{
    static AVCodecContext av;
    s->avctx=&av;
    s->cur_pic=&s->frames[0]; s->next_pic=&s->frames[1];
    s->cur_pic->mb_type=d->mb_type;
    s->next_pic->mb_type=next_types;
    s->cur_pic->motion_val[0]=d->mv[0]; s->cur_pic->motion_val[1]=d->mv[1];
    s->mb2br_xy=d->map;
    s->intra4x4_pred_mode=d->ring;
}
static int same_state(void)
{
    SVQ3Context *a=&ctx[0],*b=&ctx[1];
    uint8_t r[24]={0}, s[24]={0};
    vive_ff_load_bits(r,&a->gb_slice); vive_ff_load_bits(s,&b->gb_slice);
    return !memcmp(r,s,sizeof(r)) && !memcmp(data,data+1,sizeof(data[0])) &&
           !memcmp(receipt,receipt+1,sizeof(receipt[0])) &&
           !memcmp(a->mv_cache,b->mv_cache,sizeof(a->mv_cache)) &&
           !memcmp(a->ref_cache,b->ref_cache,sizeof(a->ref_cache)) &&
           !memcmp(a->mb,b->mb,sizeof(a->mb)) && !memcmp(a->mb_luma_dc,b->mb_luma_dc,sizeof(a->mb_luma_dc)) &&
           !memcmp(a->intra4x4_pred_mode_cache,b->intra4x4_pred_mode_cache,sizeof(a->intra4x4_pred_mode_cache)) &&
           !memcmp(a->non_zero_count_cache,b->non_zero_count_cache,sizeof(a->non_zero_count_cache)) &&
           a->qscale==b->qscale && a->cbp==b->cbp &&
           a->intra16x16_pred_mode==b->intra16x16_pred_mode && a->chroma_pred_mode==b->chroma_pred_mode &&
           a->top_samples_available==b->top_samples_available && a->left_samples_available==b->left_samples_available;
}

int main(void)
{
    unsigned refused=0,motion=0,coeff=0,direct=0;
    uint64_t accepted=0;
    uint32_t next_types[MSTRIDE*HEIGHT]={0};
    av_log_set_callback(capture_log);
    for(int i=0;i<34*128;i++) {
        int raw=i%34,t=i/34,x=random_word()%WIDTH,y=random_word()%HEIGHT;
        int pict=raw<8 ? ((t&1)?AV_PICTURE_TYPE_P:AV_PICTURE_TYPE_B) : 1+t%3;
        int third=t&1, half=(t>>1)&1, adaptive=(t>>2)&1;
        int qp=(t*3)%32;
        uint8_t bits[96+AV_INPUT_BUFFER_PADDING_SIZE]={0};
        int initial=t%8, pos=initial;
        if(raw>0 && raw<8) {
            int is_third=0;
            if(third) { int b=random_word()&1; put_bit(bits,&pos,b);is_third=half==!b; }
            if(!is_third && half) put_bit(bits,&pos,random_word());
        }
        if(raw==8) {
            for(int j=0;j<8;j++)
                put_code(bits,&pos,t%11==0&&j==2?32:t%5==0?24:t%3==0?random_word()%25:0);
        }
        if(raw<=8 || raw==33) put_code(bits,&pos,t%13==0?51:random_word()%48);
        int delta=t%7==0?40:t%5==0?-36:0;
        put_code(bits,&pos,delta>0?2*delta-1:-2*delta);
        for(size_t j=0;j<sizeof(data[0]);j++) ((uint8_t*)&data[0])[j]=random_word();
        for(size_t j=0;j<sizeof(data[0].ring);j++) data[0].ring[j]=t%4?random_word()%5:-1;
        for(int j=0;j<MSTRIDE*(HEIGHT+1);j++) data[0].map[j]=8*(j%(2*MSTRIDE));
        data[1]=data[0];
        memset(&ctx[0],0,sizeof(ctx[0])); bind(&ctx[0],&data[0],next_types);
        SVQ3Context *s=&ctx[0]; s->mb_x=x;s->mb_y=y;s->mb_xy=x+y*MSTRIDE;s->mb_stride=MSTRIDE;
        s->mb_width=WIDTH;s->mb_height=HEIGHT;s->b_stride=PITCH;s->pict_type=pict;
        s->halfpel_flag=half;s->thirdpel_flag=third;s->qscale=qp;s->adaptive_quant=adaptive;
        s->cbp=13;s->intra16x16_pred_mode=7;s->chroma_pred_mode=3;
        for(size_t j=0;j<sizeof(s->mv_cache);j++) ((uint8_t*)s->mv_cache)[j]=random_word();
        memset(s->ref_cache,1,sizeof(s->ref_cache));
        memset(s->intra4x4_pred_mode_cache,3,sizeof(s->intra4x4_pred_mode_cache));
        memset(s->mb,0x09,sizeof(s->mb));memset(s->mb_luma_dc,0xac,sizeof(s->mb_luma_dc));
        memset(s->non_zero_count_cache,3,sizeof(s->non_zero_count_cache));
        ctx[1]=*s; bind(&ctx[1],&data[1],next_types);
        next_types[s->mb_xy]=t%3==0?UINT32_MAX:t%3==1?2:8;
        refused_motion=t%9==0?1:t%17==0?2:-1;
        refused_coefficient=t%6==0?1:t%5==0?3+t%15:-1;
        int ret[2]; memset(receipt,0,sizeof(receipt));
        for(side=0;side<2;side++) {
            ncoeff=nmotion=0;
            init_get_bits(&ctx[side].gb_slice,bits,t%31?pos:initial);
            skip_bits_long(&ctx[side].gb_slice,initial);
            ret[side]=side?ff_vive_svmb_decode(&ctx[side],raw):original_mb(&ctx[side],raw);
        }
        if(ret[0]!=ret[1] || !same_state()) {
            fprintf(stderr,"raw=%d trial=%d pos=%d,%d ret=%d/%d qp=%d/%d cbp=%d/%d fields=%u/%u,%u/%u calls=%d/%d log=%s | %s\n",
                    raw,t,get_bits_count(&ctx[0].gb_slice),get_bits_count(&ctx[1].gb_slice),ret[0],ret[1],
                    ctx[0].qscale,ctx[1].qscale,ctx[0].cbp,ctx[1].cbp,ctx[0].top_samples_available,ctx[1].top_samples_available,
                    ctx[0].left_samples_available,ctx[1].left_samples_available,receipt[0].count,receipt[1].count,receipt[0].log,receipt[1].log);
            return 1;
        }
        if(ret[0]) refused++; else accepted |= UINT64_C(1)<<raw;
        for(int j=0;j<receipt[0].count;j++) {
            int op=receipt[0].events[j].action;
            direct+=op==0;motion+=op==1;coeff+=op==2;
        }
    }
    if (accepted != (UINT64_C(1)<<34)-1 || !direct || !motion || !coeff) return 1;
    printf("reader %d/%d: 4352 macroblocks, all 34 types succeeded, %u refusals, %u direct, %u motion, %u coefficient calls matched\n",
           CACHED_BITSTREAM_READER,UNCHECKED_BITSTREAM_READER,refused,direct,motion,coeff);
    return 0;
}
