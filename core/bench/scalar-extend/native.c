#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

bool vive_extend_case(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);

int main(void) {
    uint64_t n,cap,first,stop;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64,&n,&cap,&first,&stop)==4) {
        uint64_t input[18],out[36],result=UINT64_MAX;
        assert(n<=16 && cap<=32);
        for (size_t i=0;i<n;++i) assert(scanf("%"SCNu64,&input[i+1])==1);
        input[0]=input[n+1]=UINT64_MAX;
        memset(out,0xff,sizeof(out));
        assert(vive_extend_case((uint8_t*)(input+1),n*8,(uint8_t*)(out+1),cap*8,n,cap,first,stop,&result));
        assert(input[0]==UINT64_MAX && input[n+1]==UINT64_MAX && out[0]==UINT64_MAX);
        size_t length=result>>1;
        assert(length<=cap);
        printf("%"PRIu64,result);
        for (size_t i=0;i<length;++i) printf(" %"PRIu64,out[i+1]);
        for (size_t i=length+1;i<36;++i) assert(out[i]==UINT64_MAX);
        putchar('\n');
    }
}
