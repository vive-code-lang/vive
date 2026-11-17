/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
extern bool vive_numeric_run(uint64_t,uint64_t,uint64_t *);
int main(int argc,char **argv) {
    if(argc!=3)return 2;
    unsigned input[2];
    for(unsigned i=0;i<2;++i) {if(argv[i+1][0]<'0'||argv[i+1][0]>'2'||argv[i+1][1])return 2;input[i]=(unsigned)(argv[i+1][0]-'0');}
    struct {volatile uint64_t before;uint64_t value;volatile uint64_t after;} out={
        UINT64_C(1234605616436508552),UINT64_C(18446744073709551614),UINT64_C(9833440827789222417)};
    bool ok=vive_numeric_run(input[0],input[1],&out.value);
    if(out.before!=UINT64_C(1234605616436508552)||out.after!=UINT64_C(9833440827789222417))return 5;
    printf("{\"ok\":%s,\"words\":[",ok?"true":"false");if(ok)printf("%"PRIu64,out.value);
    printf("],\"raw_words\":[%"PRIu64"]}\n",out.value);return 0;
}
