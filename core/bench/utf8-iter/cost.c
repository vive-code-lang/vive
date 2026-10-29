#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_iterate(const uint8_t*,size_t,uint8_t*,size_t,size_t,size_t,uint64_t,uint64_t,uint64_t*);

int main(int argc,char **argv) {
    assert(argc==5);
    size_t n=strtoull(argv[1],NULL,10),shape=strtoull(argv[2],NULL,10);
    uint64_t style=strtoull(argv[3],NULL,10),family=strtoull(argv[4],NULL,10),count;
    uint8_t *src=malloc(n?n:1),*dst=malloc(n*16+1);assert(src && dst);
    memset(src,'A',n);memset(dst,0xa5,n*16+1);
    const uint8_t mixed[]={'A',0xc2,0xa2,'B',0xf0,0x9f,0x99,0x82,0xe6,0x98,0x9f,0xc3,0xa9,'C','D','E'};
    if(shape)for(size_t i=0;i+sizeof mixed<=n;i+=sizeof mixed)memcpy(src+i,mixed,sizeof mixed);
    assert(vive_iterate(src,n,dst,n*16+1,0,n,style,family,&count));
    uint64_t h=17+count;
    for(size_t i=0;i<count*16;++i)h=33*h+dst[i];
    assert(dst[count*16]==0xa5);
    printf("%"PRIu64"\n",h);
    free(src);free(dst);
}
