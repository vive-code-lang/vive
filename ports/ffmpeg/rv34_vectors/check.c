/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "config.h"
#include "libavcodec/rv34.h"
#include "libavcodec/mpegutils.h"
#include "libavutil/internal.h"
#include "libavcodec/golomb.h"
#include "libavcodec/mathops.h"
#include "libavcodec/rectangle.h"
#include "libavcodec/threadprogress.h"

typedef struct Call {
    int args[8];
    int16_t vectors[2][4][2];
} Call;
typedef struct Trace { int count, row; Call calls[4]; } Trace;
static int side;
static Trace trace[2];

static void capture(RV34DecContext *r, int mode, int kind, int x, int y, int off, int w, int h, int dir)
{
    Call *p=&trace[side].calls[trace[side].count++];
    int args[]={mode,kind,x,y,off,w,h,dir};
    memcpy(p->args,args,sizeof(args));
    int base=2*(r->s.mb_x+r->s.mb_y*r->s.b8_stride);
    for(int list=0;list<2;list++)
        for(int i=0;i<4;i++)
            memcpy(p->vectors[list][i],r->s.cur_pic.motion_val[list][base+(i&1)+(i>>1)*r->s.b8_stride],4);
}
static void rv34_mc_1mv(RV34DecContext *r,int k,int x,int y,int at,int w,int h,int d)
{ capture(r,0,k,x,y,at,w,h,d); }
static void rv34_mc_2mv(RV34DecContext *r,int k)
{ capture(r,1,k,0,0,0,2,2,0); }
static void rv34_mc_2mv_skip(RV34DecContext *r)
{ capture(r,2,RV34_MB_P_8x8,0,0,0,1,1,0); }
static void wait_row(const ThreadProgress *ref, int row) { trace[side].row=row+1; }
#define ff_thread_progress_await wait_row
#define rv34_decode_mv stock_decode
#include "stock_vectors.h"
#undef rv34_decode_mv
#include "rv34_vectors_adapter.h"

static unsigned rand32(void)
{
    static uint32_t s=7297511;
    s^=s<<13; s^=s>>17; s^=s<<5;
    return s;
}
static void bit(uint8_t *data, int *pos, unsigned v)
{
    data[*pos>>3] |= (v&1)<<(7-(*pos&7));
    (*pos)++;
}
static void encode(uint8_t *data, int *pos, int value)
{
    unsigned raw=value>0?2*value:-2*value+1U, n=31-__builtin_clz(raw);
    while (n) {
        bit(data,pos,0);
        bit(data,pos,raw>>--n);
    }
    bit(data,pos,1);
}

int main(void)
{
    static RV34DecContext r[2];
    static AVCodecContext av;
    static MPVPicture future;
    static int16_t mv[2][2][200][2], next[200][2];
    static uint32_t cur_type[30], next_type[30];
    uint8_t data[128+AV_INPUT_BUFFER_PADDING_SIZE];
    unsigned failed=0,calls=0;
    const uint32_t masks[]={0,MB_TYPE_FORWARD_MV,MB_TYPE_BACKWARD_MV,MB_TYPE_FORWARD_MV|MB_TYPE_BACKWARD_MV,~0U};
    const uint32_t future_kinds[]={MB_TYPE_INTRA4x4,MB_TYPE_SKIP,MB_TYPE_16x16,MB_TYPE_16x8,MB_TYPE_8x16,MB_TYPE_8x8};
    for (int t=0;t<6144;t++) {
        int kind=t%12, pos=rand32()%8, len=pos, x=rand32()%5,y=rand32()%4;
        memset(data,0,sizeof(data));
        switch ((t/12)%5) {
        case 0: break;
        case 1: memset(data,0x55,32);len=256;break;
        case 2:
            for(int i=0;i<32;i++) data[i]=rand32();
            len=rand32()%250+6; break;
        default:
            for(int i=0;i<8;i++) {
                static const int limits[]={-32768,-32767,-16384,-128,-1,0,1,127,16383,32767,32768};
                int v=(int)(rand32()%32001)-16000;
                if (t & 64) v=limits[rand32()%(sizeof(limits)/sizeof(*limits))];
                encode(data,&len,v);
            }
            if(t&32) len-=rand32()%20;
        }
        if(len<pos) len=pos;
        int third=(t/60)&1,pframe=(t/120)&1;
        av.active_thread_type=(t/240)&1?FF_THREAD_FRAME:0;
        uint32_t which=rand32()%5, fkind=rand32()%6;
        cur_type[x+y*6]=masks[which];next_type[x+y*6]=future_kinds[fkind];
        for(int i=0;i<200;i++) for(int d=0;d<2;d++) {
            next[i][d]=rand32();
            for(int l=0;l<2;l++) mv[0][l][i][d]=rand32();
        }
        memcpy(mv[1],mv[0],sizeof(mv[0]));
        for(int i=0;i<12;i++) r[0].avail_cache[i]=r[1].avail_cache[i]=masks[rand32()%5];
        memset(trace,0,sizeof(trace));
        int w1=(int)(rand32()%33000)-8192, w2=16384-w1, ret[2];
        for(side=0;side<2;side++) {
            RV34DecContext *s=&r[side];MpegEncContext *m=&s->s;
            m->avctx=&av;m->mb_x=x;m->mb_y=y;m->mb_width=5;m->mb_stride=6;m->b8_stride=13;
            m->pict_type=pframe?AV_PICTURE_TYPE_P:AV_PICTURE_TYPE_B;
            m->cur_pic.mb_type=cur_type;m->next_pic.mb_type=next_type;m->next_pic.ptr=&future;
            m->cur_pic.motion_val[0]=mv[side][0]+32;m->cur_pic.motion_val[1]=mv[side][1]+32;
            m->next_pic.motion_val[0]=next+32;s->rv30=third;s->mv_weight1=w1;s->mv_weight2=w2;
            init_get_bits(&s->gb,data,len);skip_bits_long(&s->gb,pos);
            ret[side]=side?rv34_decode_mv(s,kind):stock_decode(s,kind);
        }
        int a=get_bits_count(&r[0].gb),b=get_bits_count(&r[1].gb);
        uint8_t state_a[24]={0}, state_b[24]={0};
        vive_ff_load_bits(state_a,&r[0].gb); vive_ff_load_bits(state_b,&r[1].gb);
        if(ret[0]!=ret[1] || a!=b || memcmp(state_a,state_b,sizeof(state_a)) || memcmp(r[0].dmv,r[1].dmv,sizeof(r[0].dmv)) ||
           memcmp(mv[0],mv[1],sizeof(mv[0])) || memcmp(trace,trace+1,sizeof(Trace))) {
            fprintf(stderr,"case %d kind %d reader %d/%d pos %d size %d cursor %d/%d ret %d/%d dmv %d trace %d field %d\n",
                    t,kind,CACHED_BITSTREAM_READER,UNCHECKED_BITSTREAM_READER,pos,len,a,b,ret[0],ret[1],
                    memcmp(r[0].dmv,r[1].dmv,sizeof(r[0].dmv)),memcmp(trace,trace+1,sizeof(Trace)),memcmp(mv[0],mv[1],sizeof(mv[0])));
            return 1;
        }
        failed+=ret[0]<0;calls+=trace[0].count;
    }
    printf("reader %d/%d: 6144 macroblocks, %u refused vector codes, %u prediction calls matched stock\n",
           CACHED_BITSTREAM_READER,UNCHECKED_BITSTREAM_READER,failed,calls);
    return 0;
}
