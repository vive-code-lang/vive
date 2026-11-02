// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Include the original private decoder to capture the same reference used in
// the archived native observer. No Vive code participates in this capture.
#include "libavcodec/h264_cabac.c"
#include <stdio.h>
#include <string.h>
static uint32_t random_state=264;
static uint32_t random_word(void){random_state^=random_state<<13;random_state^=random_state>>17;random_state^=random_state<<5;return random_state;}
static void little32(uint8_t *p,uint32_t v){for(int i=0;i<4;++i)p[i]=v>>(8*i);}
static void cursor(uint8_t out[12],const CABACContext *c,const uint8_t *src){
    little32(out,c->low);little32(out+4,c->range);little32(out+8,c->bytestream-src);
}
static int capture(int shape,int index) {
    static H264Context h;
    static H264SliceContext sl;
    static SPS sps;
    _Alignas(32) uint8_t src[128];
    uint8_t before[1024],old_rc[12],new_rc[12],old_nnz[120],order[16],scan[16];
    _Alignas(32) uint8_t coefficients[256]={0};
    uint32_t factors[16];
    for(unsigned i=0;i<sizeof src;++i)src[i]=random_word();
    memset(&sl,0,sizeof sl);
    const int field=index%16==0,wide=index%4==0,ctx=(index%3==0?24:11)+index%3;
    sps.bit_depth_luma=wide?10:8;h.ps.sps=&sps;h.pixel_shift=wide;
    sl.qscale=20+index%14;sl.cabac_init_idc=index%3;
    sl.slice_type_nos=index%3==0?AV_PICTURE_TYPE_B:AV_PICTURE_TYPE_P;
    sl.mb_field_decoding_flag=field;
    ff_h264_init_cabac_states(&h,&sl);
    if(ff_init_cabac_decoder(&sl.cabac,src,sizeof(src)-4)<0)return 0;
    memcpy(before,sl.cabac_state,sizeof before);cursor(old_rc,&sl.cabac,src);
    for(unsigned i=0;i<sizeof old_nnz;++i)sl.non_zero_count_cache[i]=((i+index)%9==0)?3:0;
    memcpy(old_nnz,sl.non_zero_count_cache,sizeof old_nnz);
    static const uint8_t zigzag[16]={0,1,4,8,5,2,3,6,9,12,13,10,7,11,14,15};
    memcpy(scan,zigzag,sizeof scan);memset(order,0xa5,sizeof order);
    for(int i=0;i<16;++i)factors[i]=64+(index+i)%5*8;
    uint64_t result=0;
    if(shape<3){
        const int blocks=shape==2?4:1;
        int total=0;
        for(int block=0;block<blocks;++block){
            int16_t *p=(int16_t *)(coefficients+(32U<<wide)*block);
            decode_cabac_residual_nondc(&h,&sl,p,2,block,scan,factors,16);
            int nonzero=sl.non_zero_count_cache[scan8[block]],found=0;
            for(int i=0;i<16;++i){
                int v=wide?((int32_t*)p)[scan[i]]:p[scan[i]];
                if(v)order[found++]=i;
            }
            if(found!=nonzero)return -1;
            total+=nonzero;
        }
        if((shape==0 && total!=0)||(shape==1 && total==0)||(shape==2 && (total<12||total>36)))return 0;
        result=shape==2?4:total;
    }else{
        int bit=get_cabac(&sl.cabac,&sl.cabac_state[ctx]);
        int stop=bit?get_cabac_terminate(&sl.cabac):0;
        int code=!bit?0:stop?2:1;
        if(code!=shape-3)return 0;
        result=(uint32_t)sl.cabac.low|((uint64_t)sl.cabac.range<<32)|
            ((uint64_t)(sl.cabac.bytestream-src-AV_RL32(old_rc+8))<<42)|((uint64_t)code<<45);
    }
    cursor(new_rc,&sl.cabac,src);
    uint8_t header[4]={shape,field,wide,ctx},encoded_result[8];
    little32(encoded_result,result);little32(encoded_result+4,result>>32);
    fwrite(header,1,4,stdout);fwrite(src,1,sizeof src,stdout);
    if(shape==0)fwrite(before,1,sizeof before,stdout);
    unsigned changes=0;
    for(unsigned i=0;i<sizeof before;++i)changes+=before[i]!=sl.cabac_state[i];
    fputc(changes&255,stdout);fputc(changes>>8,stdout);
    for(unsigned i=0;i<sizeof before;++i)if(before[i]!=sl.cabac_state[i]){
        fputc(i&255,stdout);fputc(i>>8,stdout);fputc(sl.cabac_state[i],stdout);
    }
    fwrite(old_rc,1,12,stdout);fwrite(new_rc,1,12,stdout);
    fwrite(old_nnz,1,sizeof old_nnz,stdout);fwrite(sl.non_zero_count_cache,1,sizeof old_nnz,stdout);
    fwrite(scan,1,sizeof scan,stdout);fwrite(factors,4,16,stdout);
    fwrite(coefficients,1,sizeof coefficients,stdout);fwrite(order,1,sizeof order,stdout);
    fwrite(encoded_result,1,sizeof encoded_result,stdout);return 1;
}
int main(void){
    fwrite(ff_h264_cabac_tables,1,1280,stdout);
    for(int shape=0;shape<6;++shape)for(int i=0;i<32;){
        int captured=capture(shape,i);
        if(captured<0)return 1;
        i+=captured;
    }
    return ferror(stdout);
}
