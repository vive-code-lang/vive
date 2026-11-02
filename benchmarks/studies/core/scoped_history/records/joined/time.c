#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef bool (*run_fn)(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
static uint64_t now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*UINT64_C(1000000000)+t.tv_nsec;}
int main(int argc,char **argv){
    if(argc!=7)return 2;
    void *lib=dlopen(argv[1],RTLD_NOW);if(!lib)return 3;
    run_fn run=(run_fn)dlsym(lib,argv[2]);void(*inject)(int)=(void(*)(int))dlsym(lib,"inject_failure");
    unsigned(*creates)(void)=(unsigned(*)(void))dlsym(lib,"creation_count");
    if(!run||!inject||!creates)return 4;
    size_t n=strtoul(argv[3],NULL,10)*6,reps=strtoul(argv[6],NULL,10);
    size_t visible=!strcmp(argv[4],"fit")?n:n-2;
    int mode=strcmp(argv[5],"skip")!=0,fail=!strcmp(argv[5],"refuse");
    uint8_t *a=malloc(n+64),*b=malloc(n+64),*c=malloc(64);
    for(size_t i=0;i<n+64;++i){a[i]=(uint8_t)(i*19+107);b[i]=(uint8_t)(i*41+53);}
    for(size_t i=0;i<64;++i)c[i]=(uint8_t)(i*57+43);
    uint64_t sum=0,code,pos,value,x,y;
    unsigned before=creates();bool ok=true;uint64_t begin=now();
    for(size_t i=0;i<reps;++i){
        unsigned slot=i&31,at=slot%3;inject(fail);
        ok&=run(a+(slot&7),visible+at,b+(slot&3),visible+at,c,16,at,n+at,slot*11,mode,&code,&pos,&value,&x,&y);
        sum+=code*17+pos*31+value*131+x*3+y;
    }
    uint64_t elapsed=now()-begin;unsigned starts=creates()-before;
    free(a);free(b);free(c);dlclose(lib);
    if(!ok||starts!=reps*(unsigned)mode)return 5;
    printf("%" PRIu64 " %zu %" PRIu64 " %u\n",elapsed,reps,sum,starts);return 0;
}
