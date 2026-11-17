/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#include "libavutil/mem_internal.h"
#include "libavcodec/mpegutils.h"
#include "libavcodec/rv34.h"
#include "libavcodec/rv34data.h"
#include "libavcodec/rectangle.h"

static uint32_t seed = 0x73233461;
static uint32_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5; return seed; }
static RV34VLC books[2];
static int setup_type, mask, seed_mode, reject, side, calls[2];
static int trace[2][25][6];
static RV34VLC *choose_vlc_set(int quant, int mod, int type) { return books + !!type; }
static int fake_cbp(GetBitContext *gb, const RV34VLC *book, int group) { return mask; }
static int block(int16_t *dst, GetBitContext *gb, const RV34VLC *book, int fc, int sc, int dc, int ac1, int ac2)
{
    int n=calls[side]++;
    int args[]={book==books+1,fc,sc,dc,ac1,ac2};
    memcpy(trace[side][n],args,sizeof(args));
    int has_ac=(seed_mode+n)%3!=0;
    dst[0]=(seed_mode%13)-7;
    if(has_ac) for(int i=1;i<16;i++) dst[i]=(i+n)%17-8;
    return has_ac;
}
static int info(RV34DecContext *r) { return reject==1?-1:setup_type; }
static int modes(RV34DecContext *r, GetBitContext *gb, int8_t *m)
{
    for(int j=0;j<4;j++) for(int i=0;i<4;i++) m[i+j*r->intra_types_stride]=(i+j+seed_mode)%9;
    return reject==2?-1:0;
}
static int vectors(RV34DecContext *r,int type) { return reject==3?-1:0; }
#define rv34_decode_cbp fake_cbp
#define rv34_decode_block block
#define rv34_decode_mv vectors
#define rv34_decode_inter_macroblock original_inter
#define rv34_decode_intra_macroblock original_intra
#include "stock_macroblock.h"
#undef rv34_decode_inter_macroblock
#undef rv34_decode_intra_macroblock
#include "rv34_macroblock_adapter.h"

enum { COUNT=24, PITCH=48, MPITCH=13 };
typedef struct State {
    uint8_t planes[3][PITCH*40], chroma[COUNT], quant[COUNT], type[COUNT];
    int8_t modes[8*8];
    uint16_t luma[COUNT], deblock[COUNT];
    uint32_t flags[COUNT];
} State;

int main(void)
{
    static RV34DecContext r[2];
    static State storage[2];
    static AVCodecContext av;
    static int16_t mv[180][2];
    uint8_t input[AV_INPUT_BUFFER_PADDING_SIZE+2]={0}, dc[2][32];
    unsigned total=0, errors=0, coeff_blocks=0;
    av_force_cpu_flags(0); av_log_set_level(AV_LOG_QUIET);
    for(int i=0;i<32;i++) { dc[0][i]=i; dc[1][i]=(7*i)&31; }
    for(int k=0;k<2;k++) {
        RV34DecContext *q=&r[k]; MpegEncContext *s=&q->s; State *v=&storage[k];
        ff_rv34dsp_init(&q->rdsp); ff_h264_pred_init(&q->h,AV_CODEC_ID_RV40,8,1);
        q->decode_mb_info=info; q->decode_intra_types=modes;
        q->intra_types_stride=8; q->luma_dc_quant_i=dc[0];q->luma_dc_quant_p=dc[1];
        q->cbp_luma=v->luma; q->cbp_chroma=v->chroma; q->deblock_coefs=v->deblock; q->mb_type=v->type;
        s->cur_pic.mb_type=v->flags; s->cur_pic.qscale_table=(int8_t*)v->quant;
        s->cur_pic.motion_val[0]=mv+MPITCH+4; s->avctx=&av;
        s->mb_width=4;s->mb_height=4;s->mb_stride=6;s->b8_stride=MPITCH;
    }
    for(int i=0;i<4096;i++) {
        setup_type=i%12; seed_mode=rnd()%1000; mask=rnd()&0xffffff;
        int x=rnd()%4,y=rnd()%4, quant=rnd()%32, slice_intra=i&1, third=(i>>1)&1;
        int large=rnd()&1, pred=rnd()&3;
        reject=i%7==0?1:i%11==0?2:i%13==0?3:0;
        input[0]=(large<<7)|(pred<<5);
        for(size_t j=0;j<sizeof(storage[0]);j++) ((uint8_t*)&storage[0])[j]=rnd();
        for(int j=0;j<180;j++) for(int a=0;a<2;a++) mv[j][a]=(int)(rnd()%15)-7;
        storage[1]=storage[0];calls[0]=calls[1]=0;memset(trace,0,sizeof(trace));
        int ret[2], start=14*PITCH+8;
        for(side=0;side<2;side++) {
            RV34DecContext *q=&r[side]; MpegEncContext *s=&q->s;
            s->mb_x=x;s->mb_y=y;s->resync_mb_x=x?1:0;s->resync_mb_y=0;s->first_slice_line=y==0;
            s->pict_type=(i&2)?AV_PICTURE_TYPE_P:AV_PICTURE_TYPE_B;
            s->linesize=s->uvlinesize=(i&4)?-PITCH:PITCH;
            for(int c=0;c<3;c++) s->dest[c]=storage[side].planes[c]+start+(s->linesize<0?10*PITCH:0);
            q->rv30=third; q->si.quant=quant;q->si.vlc_set=i&3;
            q->luma_vlc=1;q->chroma_vlc=0;q->cur_vlcs=books;q->is16=i&1;q->block_type=4;
            memset(q->block,0,sizeof(q->block));init_get_bits(&q->gb,input,8);
            if(slice_intra) ret[side]=(side?rv34_decode_intra_macroblock:original_intra)(q,storage[side].modes);
            else ret[side]=(side?rv34_decode_inter_macroblock:original_inter)(q,storage[side].modes);
        }
        if(ret[0]!=ret[1] || memcmp(storage,storage+1,sizeof(State)) || memcmp(trace[0],trace[1],sizeof(trace[0])) ||
           calls[0]!=calls[1] || get_bits_count(&r[0].gb)!=get_bits_count(&r[1].gb) ||
           memcmp(r[0].block,r[1].block,sizeof(r[0].block)) || memcmp(r[0].avail_cache,r[1].avail_cache,sizeof(r[0].avail_cache)) ||
           r[0].is16!=r[1].is16 || r[0].block_type!=r[1].block_type || r[0].luma_vlc!=r[1].luma_vlc ||
           r[0].chroma_vlc!=r[1].chroma_vlc || r[0].cur_vlcs!=r[1].cur_vlcs) {
            fprintf(stderr,"macroblock case %d kind %d intra %d error %d return %d/%d calls %d/%d\n",i,setup_type,slice_intra,reject,ret[0],ret[1],calls[0],calls[1]);
            return 1;
        }
        total++; errors+=ret[0]<0; coeff_blocks+=calls[0];
    }
    printf("%u macroblocks matched including %u refused headers and %u coefficient block dispatches\n",total,errors,coeff_blocks);
    return 0;
}
