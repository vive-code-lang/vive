/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Scalar publication observer: false retains sentinel; true may publish zero. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>
#ifndef VIVE_ARITHMETIC_ARITY
#error "define the frozen concrete entry arity"
#endif
#if VIVE_ARITHMETIC_ARITY == 1
extern bool vive_template_match_run(uint64_t,uint64_t *);
#elif VIVE_ARITHMETIC_ARITY == 2
extern bool vive_template_match_run(uint64_t,uint64_t,uint64_t *);
#elif VIVE_ARITHMETIC_ARITY == 3
extern bool vive_template_match_run(uint64_t,uint64_t,uint64_t,uint64_t *);
#else
#error "arithmetic receiver requires one, two or three scalar inputs"
#endif
int main(int argc,char **argv) {
    if(argc!=VIVE_ARITHMETIC_ARITY+1)return 2;
    uint64_t input[3]={0,0,0};
    for(unsigned i=0;i<VIVE_ARITHMETIC_ARITY;++i) {
        if(argv[i+1][0]<'0'||argv[i+1][0]>'9')return 2;
        errno=0;char *end=NULL;unsigned long long value=strtoull(argv[i+1],&end,10);
        if(errno||!end||*end||(unsigned long long)(uint64_t)value!=value)return 2;
        input[i]=(uint64_t)value;
    }
    struct {volatile uint64_t before;uint64_t value;volatile uint64_t after;} out={
        UINT64_C(1234605616436508552),UINT64_C(987654321),UINT64_C(9833440827789222417)};
#if VIVE_ARITHMETIC_ARITY == 1
    bool ok=vive_template_match_run(input[0],&out.value);
#elif VIVE_ARITHMETIC_ARITY == 2
    bool ok=vive_template_match_run(input[0],input[1],&out.value);
#else
    bool ok=vive_template_match_run(input[0],input[1],input[2],&out.value);
#endif
    if(out.before!=UINT64_C(1234605616436508552)||out.after!=UINT64_C(9833440827789222417))return 5;
    printf("{\"ok\":%s,\"words\":[",ok?"true":"false");
    if(ok)printf("%"PRIu64,out.value);
    printf("],\"raw_words\":[%"PRIu64"]}\n",out.value);return 0;
}
