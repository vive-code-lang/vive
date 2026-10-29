#include <assert.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_edited(uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);

int main(int argc,char **argv){
    assert(argc==5);
    size_t n=strtoull(argv[1],0,10),mode=strtoull(argv[2],0,10),policy=strtoull(argv[3],0,10),sparse=strtoull(argv[4],0,10);
    size_t limit=policy==3 ? 16 : n+1,change=policy==3 ? 1 : policy;
    uint64_t *image=malloc((2*n+1)*8),seen=UINT64_MAX;assert(image);
    memset(image,0xff,(2*n+1)*8);
    assert(vive_edited((uint8_t*)image,n*16,sparse ? n*4 : n,n,11,limit,mode,change,&seen));
    assert(seen==(limit<n ? limit : n) && image[2*n]==UINT64_MAX);
    uint8_t *visited=calloc(n?n:1,1);assert(visited);
    for(size_t i=0;i<seen;++i){uint64_t id=image[i];assert(id<n && !visited[id]);visited[id]=1;}
    for(size_t i=seen;i<n;++i)assert(image[i]==UINT64_MAX);
    for(size_t i=0;i<n;++i)assert(image[n+i]==(i^(visited[i] && change ? 512u : 256u)));
    printf("%"PRIu64"\n",(seen*33+n)*33+change);
    free(visited);free(image);
}
