// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Capture stock add_sorted and build_def_list on reference-list regimes from
// the archived P/B frame and field streams.
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/h264_refs.c"
#include <stdio.h>
#include <stdarg.h>
#include <string.h>
void av_log(void *unused,int level,const char *fmt,...) {
    (void)unused;(void)level;
    va_list args;va_start(args,fmt);vfprintf(stderr,fmt,args);va_end(args);
}
static H264Picture pictures[32];
static AVFrame frames[32];
static uint8_t pixels[32][AV_NUM_DATA_POINTERS][8];
static void put32(uint8_t *p,unsigned v){for(int i=0;i<4;++i)p[i]=v>>(8*i);}
int main(void){
    H264Picture *input[32],*sorted[32];H264Ref refs[64];
    for(int family=0;family<3;++family)for(int sample=0;sample<48;++sample){
        uint8_t raw[160]={0},expected[480];memset(expected,0xa5,sizeof expected);
        int n,current=sample-24,picture=family==1?3:1+sample%2,longterm=(sample/2)%2;
        int past=0,count=0;
        if(family==0){
            int regime=sample/4;
            n=regime==0?0:regime<=2?1:2+(sample%3==0);
            for(int i=0;i<n;++i){
                int d=regime==1?-1-i:regime==2?1+i:i%2?3+i:-2-i;
                pictures[i].poc=current+d;put32(raw+4*i,pictures[i].poc);input[i]=pictures+i;
            }
            past=add_sorted(sorted,input,n,current,1);
            count=past+add_sorted(sorted+past,input,n,current,0);
            for(int j=0;j<count;++j)expected[j]=sorted[j]-pictures;
        }else{
            n=longterm?16:1+((sample/4)%3==0);
            for(int i=0;i<n;++i){
                H264Picture *p=pictures+i;
                p->f=frames+i;p->frame_num=(sample+i)%16;
                p->reference=longterm?(sample%13==0 && i==sample%16?3:0):(picture==3?3:1+(sample+i)%3);
                input[i]=p->reference?p:NULL;raw[5*i]=p->reference;put32(raw+5*i+1,p->frame_num);
                for(int j=0;j<AV_NUM_DATA_POINTERS;++j){p->f->data[j]=pixels[i][j];p->f->linesize[j]=1;}
            }
            count=build_def_list(refs,48,input,n,longterm,picture);
            for(int j=0;j<count;++j){
                const H264Ref *ref=refs+j;int slot=ref->parent-pictures;
                expected[10*j]=slot;expected[10*j+1]=picture==3?3:ref->reference;
                put32(expected+10*j+2,longterm?slot:pictures[slot].frame_num);put32(expected+10*j+6,ref->pic_id);
            }
        }
        uint8_t h[10]={family,n,picture,longterm,past,count};put32(h+6,current);
        fwrite(h,1,10,stdout);fwrite(raw,1,n*(family?5:4),stdout);fwrite(expected,1,count*(family?10:1),stdout);
    }
    return ferror(stdout);
}
