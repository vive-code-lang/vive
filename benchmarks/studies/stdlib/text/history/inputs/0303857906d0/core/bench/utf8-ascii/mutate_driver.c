#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_ascii_mut_work(const uint8_t *,size_t,uint64_t,uint64_t *);
int main(int argc,char **argv) {
    if(argc!=4)return 2;
    size_t n=strtoull(argv[1],0,10);
    unsigned shape=strtoul(argv[2],0,10),mode=strtoul(argv[3],0,10);
    uint8_t *src=malloc(n?n:1);
    assert(src);
    const uint8_t mixed[]={0xc3,0xa9,'s','Z'},non_ascii[]={0xc3,0xa9};
    for(size_t i=0;i<n;i++) {
        switch(shape) {
            case 0:src[i]='a'+i%26;break;
            case 1:src[i]='A'+i%26;break;
            case 2:src[i]="aB3@"[i%4];break;
            case 3:src[i]=mixed[i%4];break;
            default:src[i]=non_ascii[i%2];break;
        }
    }
    if(n && src[n-1]==0xc3)src[n-1]='!';
    uint64_t h=0;
    assert(vive_ascii_mut_work(src,n,mode,&h));
    printf("%" PRIu64 "\n",h);free(src);
}
