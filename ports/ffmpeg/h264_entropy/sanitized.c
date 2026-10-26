/* Sanitizer host: read the independent encoder's original coefficient blocks.
 * Only the exact bytes through the logical end are allocated; no FFmpeg
 * padding or padding supplied by the Python runner is accessible. */
#include "vive_h264_entropy.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(void) {
    int nc, max, start, stop;
    char hex[4096];
    unsigned valid=0, truncated=0;
    while (scanf("%d%d%d%d%4095s",&nc,&max,&start,&stop,hex)==5) {
        uint8_t wanted[68]={0};
        int32_t coeff; unsigned total=0;
        for (int i=0;i<max;++i) {
            if (scanf("%d",&coeff)!=1) return 2;
            total+=coeff!=0;
            for (int j=0;j<4;++j) wanted[4+4*i+j]=(uint32_t)coeff>>(8*j);
        }
        wanted[0]=(uint8_t)total;
        for (int end=start;end<=stop;++end) {
            size_t n=((size_t)end+7)/8;
            uint8_t *src=n?malloc(n):NULL, result[68], sentinel[68];
            memset(sentinel,0xa5,sizeof sentinel);
            memcpy(result,sentinel,sizeof result);
            for (size_t i=0;i<n;++i) {
                char tmp[3]={hex[2*i],hex[2*i+1],0};
                src[i]=(uint8_t)strtoul(tmp,NULL,16);
            }
            uint64_t next=UINT64_MAX;
            bool ok=vive_h264_cavlc(src,n,start,end,nc,max,result,sizeof result,&next);
            free(src);
            if(end==stop){
                if (!ok || next!=(uint64_t)stop || memcmp(result,wanted,sizeof result)) return 1;
                ++valid;
            } else {
                if (ok || next!=UINT64_MAX || memcmp(result,sentinel,sizeof result)) return 1;
                ++truncated;
            }
        }
    }
    printf("{\"valid\":%u,\"truncated\":%u}\n",valid,truncated);
    return ferror(stdin)?2:0;
}
