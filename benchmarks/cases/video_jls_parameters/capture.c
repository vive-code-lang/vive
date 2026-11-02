// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "config.h"
#include "libavcodec/jpegls.h"
#include <stdio.h>
int main(void){
    int maxvals[]={0,1,2,3,7,15,31,63,126,127,128,129,254,255,256,4094,4095,4096,65534,65535};
    int nears[]={0,1,2,3,7,15,31,127,255};
    for(int all=0;all<=1;++all)for(unsigned i=0;i<180;++i){
        unsigned mask=i%16;JLSState s={0};s.bpp=2+(i*7)%15;s.near=nears[(i*4)%9];s.maxval=maxvals[(i*13)%20];
        s.T1=mask&1?1+i%251:0;s.T2=mask&2?17+i%397:0;s.T3=mask&4?41+i%1613:0;s.reset=mask&8?1+i%255:0;
        printf("%d %d %d %d %d %d %d %d ",s.bpp,s.near,all,s.maxval,s.T1,s.T2,s.T3,s.reset);
        ff_jpegls_reset_coding_parameters(&s,all);
        printf("%d %d %d %d %d ",s.maxval,s.T1,s.T2,s.T3,s.reset);ff_jpegls_init_state(&s);
        printf("%d %d %d %d %d %d\n",s.twonear,s.range,s.qbpp,s.bpp,s.limit,s.A[0]);
    }
}
