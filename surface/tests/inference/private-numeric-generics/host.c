/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Pure scalar publication observer. No callback/order/lifecycle observation. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>
#ifndef VIVE_GENERIC_ARITY
#error "define the frozen entry arity explicitly"
#endif
#if VIVE_GENERIC_ARITY == 0
extern bool vive_generic_run(uint64_t *);
#elif VIVE_GENERIC_ARITY == 2
extern bool vive_generic_run(uint64_t,uint64_t,uint64_t *);
#else
#error "receiver supports the frozen zero or two scalar input entries only"
#endif
int main(int argc,char **argv) {
    if(argc!=VIVE_GENERIC_ARITY+1)return 2;
    uint64_t input[2]={0,0};
    for(unsigned i=0;i<VIVE_GENERIC_ARITY;++i) {
        if(argv[i+1][0]<'0'||argv[i+1][0]>'9')return 2;
        errno=0;char *end=NULL;unsigned long long value=strtoull(argv[i+1],&end,10);
        if(errno||!end||*end)return 2;input[i]=(uint64_t)value;
    }
    struct {volatile uint64_t before;uint64_t value;volatile uint64_t after;} out={
        UINT64_C(1234605616436508552),UINT64_C(18446744073709551614),UINT64_C(9833440827789222417)};
#if VIVE_GENERIC_ARITY == 0
    bool ok=vive_generic_run(&out.value);
#else
    bool ok=vive_generic_run(input[0],input[1],&out.value);
#endif
    if(out.before!=UINT64_C(1234605616436508552)||out.after!=UINT64_C(9833440827789222417))return 5;
    printf("{\"ok\":%s,\"words\":[",ok?"true":"false");if(ok)printf("%"PRIu64,out.value);
    printf("],\"raw_words\":[%"PRIu64"]}\n",out.value);return 0;
}
