#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_ascii_work(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t *);
int main(int argc,char **argv) {
    if (argc != 4) return 2;
    size_t n=strtoull(argv[1],0,10);
    unsigned shape=strtoul(argv[2],0,10),mode=strtoul(argv[3],0,10);
    uint8_t *left=malloc(n?n:1), *right=malloc(n?n:1);
    assert(left && right);
    for(size_t i=0;i<n;i++) {
        left[i]=(uint8_t)('a'+i%26);
        right[i]=shape==1?left[i]-32:left[i];
    }
    if(n && shape==2) right[n-1]='!';
    if(n && shape==5) right[0]='!';
    if(n>=2 && (shape==3 || shape==4)) {
        size_t i=shape==3?n-2:0;
        left[i]=right[i]=0xc3;
        left[i+1]=0x89;right[i+1]=shape==3?0xa9:0x89;
    }
    uint64_t result=9;
    assert(vive_ascii_work(left,n,right,n,mode,&result));
    printf("%" PRIu64 "\n",result);
    free(left);free(right);
}
