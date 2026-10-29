#include <assert.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_searching(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char **argv){
    assert(argc==5);
    uint64_t n=strtoull(argv[1],0,10),pivot=strtoull(argv[2],0,10),rounds=strtoull(argv[3],0,10),mode=strtoull(argv[4],0,10);
    uint64_t digest=0,expected=0,scale=mode==1?3:2;
    assert(vive_searching(n,pivot,rounds,mode,&digest));
    for(uint64_t i=0;i<rounds;++i){
        uint64_t needle=(i*2654435761u+17)&(2*n-1);
        uint64_t pos=needle/scale+(needle%scale!=0);
        if(pos>n)pos=n;
        uint64_t found=mode!=2&&pos<n&&scale*pos==needle;
        expected=expected*257+2*pos+found;
    }
    assert(digest==expected);
    printf("%"PRIu64"\n",digest);
}
