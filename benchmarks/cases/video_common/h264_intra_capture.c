// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Compile against the configured FFmpeg n8.1.1 source and build include trees.
// This fixture calls the original portable predictor bodies directly.
#include "config.h"
#include "libavutil/attributes.h"
#include "libavutil/avassert.h"
#include "libavutil/intreadwrite.h"
#include "libavcodec/codec_id.h"
#include "libavcodec/h264pred.h"
#include "libavcodec/mathops.h"
#define BIT_DEPTH 8
#include "libavcodec/h264pred_template.c"
#undef BIT_DEPTH
#define BIT_DEPTH 10
#include "libavcodec/h264pred_template.c"
#undef BIT_DEPTH
#include <stdio.h>
static uint32_t rng=264;
static uint32_t random_word(void){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
static void capture(unsigned kind,unsigned mode,unsigned h,unsigned depth,unsigned reverse) {
    const unsigned unit=depth==8?1:2,width=kind?8:4;
    const int stride=reverse?-32:32,origin=32*(reverse?h:1)+8;
    _Alignas(32) uint8_t plane[640],right[4];
    for(unsigned i=0;i<sizeof plane;i+=unit){
        unsigned v=random_word()&((1u<<depth)-1);
        plane[i]=v;if(unit==2)plane[i+1]=v>>8;
    }
    for(unsigned i=0;i<4;++i)right[i]=random_word();
    uint8_t header[5]={kind,mode,h,depth,reverse};
    fwrite(header,1,5,stdout);fwrite(right,1,4,stdout);fwrite(plane,1,sizeof plane,stdout);
    if(!kind){
        void (*const direction[])(uint8_t*,const uint8_t*,ptrdiff_t)={pred4x4_down_left_8_c,pred4x4_down_right_8_c,
            pred4x4_vertical_right_8_c,pred4x4_horizontal_down_8_c,pred4x4_vertical_left_8_c,pred4x4_horizontal_up_8_c};
        direction[mode-7](plane+origin,right,stride);
    }else if(h==8 && depth==8)pred8x8_plane_8_c(plane+origin,stride);
    else if(h==16 && depth==8)pred8x16_plane_8_c(plane+origin,stride);
    else if(h==8)pred8x8_plane_10_c(plane+origin,stride);
    else pred8x16_plane_10_c(plane+origin,stride);
    for(unsigned y=0;y<h;++y)fwrite(plane+origin+(int)y*stride,1,width*unit,stdout);
}
int main(void){
    for(unsigned i=0;i<4;++i)for(unsigned sign=0;sign<2;++sign){
        for(unsigned mode=7;mode<=12;++mode)capture(0,mode,4,8,sign);
        for(unsigned h=8;h<=16;h+=8)for(unsigned depth=8;depth<=10;depth+=2)capture(1,3,h,depth,sign);
    }
    return ferror(stdout);
}
