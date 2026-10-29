#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_copy_case(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);

int main(void) {
    uint64_t n,cap,m,lo,count,first,stop;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64,
                 &n,&cap,&m,&lo,&count,&first,&stop)==7) {
        uint64_t in[34], saved[34], out[50], result;
        assert(n <= 16 && m <= 16 && n <= cap && cap <= 32);
        memset(in,0xff,sizeof(in));
        memset(out,0xff,sizeof(out));
        for (size_t i=0;i<n+m;++i) assert(scanf("%"SCNu64,&in[i+1])==1);
        memcpy(saved,in,sizeof(in));
        assert(vive_copy_case((const uint8_t *)(in+1),(n+m)*8,(uint8_t *)(out+1),(cap+m)*8,
                              n,cap,m,lo,count,first,stop,&result));
        assert(!memcmp(in,saved,sizeof(in)) && out[0]==UINT64_MAX && result>>2==n);
        printf("%"PRIu64,result);
        for (size_t i=0;i<n;++i) printf(" %"PRIu64,out[i+1]);
        for (size_t i=n;i<cap;++i) assert(out[i+1]==UINT64_MAX);
        for (size_t i=0;i<m;++i) printf(" %"PRIu64,out[cap+i+1]);
        for (size_t i=cap+m+1;i<50;++i) assert(out[i]==UINT64_MAX);
        putchar('\n');
    }
}
