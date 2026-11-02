#define _POSIX_C_SOURCE 200809L
#include <fenv.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "fits_vive.h"
extern bool fits_scalar_s16(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                            uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
static uint64_t now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return t.tv_sec*UINT64_C(1000000000)+t.tv_nsec;}
static uint64_t bits(double x){uint64_t v;memcpy(&v,&x,sizeof(v));return v;}
int main(int argc,char **argv){
    if(argc!=7)return 2;
    FILE *f=fopen(argv[1],"rb");if(!f)return 2;
    fseek(f,0,SEEK_END);size_t n=ftell(f);rewind(f);
    uint8_t *src=malloc(n),*dst=malloc(n);if(!src||!dst||fread(src,1,n,f)!=n)return 2;fclose(f);
    int repeat=atoi(argv[3]),width=atoi(argv[4]);size_t row=2*(size_t)width;
    const char *round=argv[5];int mode=!strcmp(round,"up")?FE_UPWARD:!strcmp(round,"down")?FE_DOWNWARD:!strcmp(round,"zero")?FE_TOWARDZERO:FE_TONEAREST;
    fesetround(mode);
    const double bscale=strtod("1.4282676717429E-2",NULL),bzero=strtod("4.6800000000000E2",NULL);
    const double low=(0.0-bzero)/bscale,high=(936.0-bzero)/bscale,inv=1.0/(high-low);
    const uint64_t lo=bits(low),factor=bits(inv);
    bool (*fn)(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)
         =!strcmp(argv[2],"scalar")?fits_scalar_s16:vive_fits_decode_row;
    uint64_t big=getenv("FITS_BIG")!=NULL;
    uint64_t started=0;int flags=0;
    for(int rep=0;rep<=repeat;++rep){
        if(rep==0)feclearexcept(FE_ALL_EXCEPT);
        if(rep==1)started=now();
        for(size_t i=0;i<n;i+=row)if(!fn(src+i,row,dst+i,row,16,2,0,big,0,0,0,lo,factor))return 3;
        if(!rep)flags=fetestexcept(FE_ALL_EXCEPT);
    }
    uint64_t ns=now()-started;
    if(strcmp(argv[6],"-")){FILE *o=fopen(argv[6],"wb");if(!o||fwrite(dst,1,n,o)!=n)return 2;fclose(o);}
    printf("{\"ns\":%"PRIu64",\"frames\":%d,\"pixels\":%zu,\"flags\":%d,\"low\":\"%016"PRIx64"\",\"factor\":\"%016"PRIx64"\"}\n",
           ns,repeat,n/2,flags,lo,factor);free(src);free(dst);
}
