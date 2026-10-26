/* Test I/O: feeds authored bit windows to the pinned decoder, then compares
 * its unscaled coefficients with the original independently chosen values. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int cavlc_synthetic(const uint8_t *,int,int,int,int,int32_t *,int *);
int main(void) {
    int nc, max, start, stop;
    char hex[4096];
    while (scanf("%d%d%d%d%4095s",&nc,&max,&start,&stop,hex)==5) {
        uint8_t data[2048+64]={0};
        size_t n=strlen(hex)/2;
        for(size_t i=0;i<n;++i) {
            char tmp[3]={hex[2*i],hex[2*i+1],0}; data[i]=(uint8_t)strtoul(tmp,NULL,16);
        }
        int32_t actual[16]={0}, expected[16]={0};
        int count=0, wanted=0;
        for (int i=0;i<max;++i) {
            if (scanf("%d",&expected[i])!=1) return 2;
            wanted+=expected[i]!=0;
        }
        if (cavlc_synthetic(data,start,stop,nc,max,actual,&count)!=stop ||
            count!=wanted || memcmp(expected,actual,sizeof actual)) {
            fprintf(stderr,"stock mismatch nC=%d max=%d start=%d stop=%d\n",nc,max,start,stop); return 1;
        }
    }
    return ferror(stdin) ? 2 : 0;
}
