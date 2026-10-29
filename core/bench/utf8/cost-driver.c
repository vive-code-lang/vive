#include <stdbool.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
bool vive_scan(const uint8_t*,size_t,uint64_t*);
bool vive_owned(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t*);
static const uint8_t mixed[16]={65,194,162,66,240,159,153,130,230,152,159,195,169,67,68,69};
int main(int argc,char **argv){
    if(argc!=5)return 2;
    size_t n=strtoull(argv[1],NULL,10),shape=strtoull(argv[2],NULL,10),pad=strtoull(argv[3],NULL,10);
    bool owned=strtoull(argv[4],NULL,10)!=0;
    uint8_t* base=malloc(n+8),*dst=malloc(n+1);
    if(!base||!dst)return 1;
    uint8_t* input=base+pad;
    for(size_t i=0;i<n;++i)
        input[i]=shape==1?(i%2?0xb1:0xc3):shape==2?mixed[i%16]:'A';
    if(n && shape==3)input[n-1]=0xff;
    if(n>=2 && shape==4){input[n-2]=0xf0;input[n-1]=0x90;}
    if(n && shape==5)input[0]=0xff;
    memset(dst,0xa5,n+1);
    uint64_t answer=UINT64_MAX;
    bool ok=owned?vive_owned(input,n,dst,n+1,n/2,1,&answer):vive_scan(input,n,&answer);
    uint64_t h=33*(uint64_t)ok+answer;
    if(owned)for(size_t i=0;i<n+1;++i)h=h*33+dst[i];
    printf("%"PRIu64"\n",h);
    free(base);free(dst);
}
