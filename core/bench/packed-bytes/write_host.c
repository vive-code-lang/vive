#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern bool vive_roundtrip(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_patch(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
int main(void) {
    uint8_t source[272],expected[272],dest[272];
    for (size_t i=0;i<sizeof(source);++i) source[i]=(uint8_t)(i*47+(i>>2)*17);
    size_t cases=0,refusals=0;
    for (size_t n=0;n<=128;++n) for (size_t so=0;so<8;++so) for (size_t off=0;off<8;++off) {
        for (size_t mode=0;mode<6;++mode) {
            uint64_t start=mode==3?UINT64_MAX:so;
            uint64_t dst=mode==4?UINT64_MAX:off;
            uint64_t count=mode==5?UINT64_MAX:n;
            size_t available=off+n+(mode==1?7:0);
            if (mode==2 && available) --available;
            bool valid=start<=so+n && count<=so+n-start && dst<=available && count<=available-dst;
            memset(dest,0xb9,sizeof(dest));memcpy(expected,dest,sizeof(expected));
            if (valid) memcpy(expected+9+dst,source+3+start,(size_t)count);
            uint64_t written=UINT64_MAX;
            bool ok=vive_roundtrip(source+3,so+n,dest+9,available,start,count,dst,&written);
            assert(ok==valid && written==(ok?count:UINT64_MAX));
            assert(memcmp(dest,expected,sizeof(dest))==0);
            memset(dest,0xb9,sizeof(dest));
            uint64_t first=UINT64_MAX, end=UINT64_MAX;
            if (valid) {
                end=dst;
                while (end<dst+count && expected[9+end]<128) ++end;
            }
            ok=vive_patch(source+3,so+n,dest+9,available,start,count,dst,&first);
            assert(ok==valid && first==end);
            assert(memcmp(dest,expected,sizeof(dest))==0);
            ++cases;refusals+=!ok;
        }
    }
    printf("%zu cases each for packed writes and range edits, %zu refusals each retained the destination and result\n",cases,refusals);
}
