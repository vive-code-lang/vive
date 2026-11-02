#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef bool (*crcfn)(const unsigned char *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool crc8_value(const unsigned char *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool crc16_value(const unsigned char *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
__attribute__((noinline,noclone))
uint64_t profile_region(crcfn fn, const unsigned char *p, size_t n, uint64_t stop) {
    uint64_t out = UINT64_MAX;
    return fn(p,n,0,stop,0,&out) ? out : UINT64_MAX;
}
int main(int argc,char **argv) {
    if (argc < 7 || (argc-3)%4) return 2;
    crcfn fn = strcmp(argv[1],"8")==0 ? crc8_value : crc16_value;
    int repeat = atoi(argv[2]);
    uint64_t digest=0;
    for(int i=3;i<argc;i+=4) {
        size_t size=strtoul(argv[i+1],0,10);
        unsigned char *buffer=malloc(size);
        FILE *input=fopen(argv[i],"rb");
        if(!input || !buffer || fread(buffer,1,size,input)!=size || fclose(input))return 3;
        uint64_t stop=strtoull(argv[i+2],0,10),expected=strtoull(argv[i+3],0,10);
        for(int j=0;j<repeat;j++) {
            uint64_t value=profile_region(fn,buffer,size,stop);
            if(value!=expected)return 4;
            digest=digest*UINT64_C(1099511628211)+value;
        }
        free(buffer);
    }
    printf("%llu\n",(unsigned long long)digest);
    return 0;
}
