#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>

extern void *phase_prepare(const uint8_t *,size_t);
extern bool phase_run(const void *,const uint8_t *,size_t,uint64_t,uint8_t *,size_t,uint64_t *);
extern void phase_drop(void *);

static size_t read_hex(const char *hex,uint8_t *bytes) {
    size_t n=hex[0]=='-'?0:strlen(hex)/2;
    for (size_t i=0;i<n;++i) {
        char pair[3]={hex[2*i],hex[2*i+1],0};
        bytes[i]=(uint8_t)strtoul(pair,NULL,16);
    }
    return n;
}
int main(int argc,char **argv) {
    assert(argc==2); int phase=atoi(argv[1]),mode,denied;
    uint64_t fork,written=UINT64_MAX;
    char kh[513],ph[1025];uint8_t keys[256],plan[512],out[8*(512+1)+2];
    assert(scanf("%d %" SCNu64 " %d %512s %1024s",&mode,&fork,&denied,kh,ph)==5 && denied==-1);
    size_t size=read_hex(kh,keys),steps=read_hex(ph,plan),cap=8*(steps+1);
    memset(out,0xa5,cap+2);
    if(phase==0){CALLGRIND_START_INSTRUMENTATION;CALLGRIND_ZERO_STATS;}
    void *tree=phase_prepare(keys,size);
    if(phase==0){CALLGRIND_STOP_INSTRUMENTATION;}
    assert(tree);
    if(phase==1){CALLGRIND_START_INSTRUMENTATION;CALLGRIND_ZERO_STATS;}
    bool ok=phase_run(tree,plan,steps,fork,out+1,cap,&written);
    if(phase==1){CALLGRIND_STOP_INSTRUMENTATION;}
    if(phase==2){CALLGRIND_START_INSTRUMENTATION;CALLGRIND_ZERO_STATS;}
    phase_drop(tree);
    if(phase==2){CALLGRIND_STOP_INSTRUMENTATION;}
    assert(ok && written==cap && out[0]==0xa5 && out[cap+1]==0xa5);
    printf("%u %" PRIu64 " ",ok,written);
    for(size_t i=0;i<cap;++i) printf("%02x",out[1+i]);
    putchar('\n');
}
