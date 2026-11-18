/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Two-input scalar adapter for unchanged #444 trace; no writer actor. */
#include "trace.h"
#include <inttypes.h>
#include <stdio.h>
extern bool vive_match_effect_run(uint64_t,uint64_t,uint64_t *);
int main(int argc,char **argv) {
    if(argc!=3 || (argv[1][0]!='0' && argv[1][0]!='1') || argv[1][1] ||
       (argv[2][0]!='0' && argv[2][0]!='1') || argv[2][1])return 2;
    uint64_t gate=(uint64_t)(argv[1][0]-'0'), fail=(uint64_t)(argv[2][0]-'0');
    struct {volatile uint64_t before;uint64_t value;volatile uint64_t after;} out={
        UINT64_C(1234605616436508552),UINT64_C(18446744073709551614),UINT64_C(9833440827789222417)};
    bw_arg_trace_reset();
    bool ok=vive_match_effect_run(gate,fail,&out.value);
    if(out.before!=UINT64_C(1234605616436508552)||out.after!=UINT64_C(9833440827789222417))return 5;
    printf("{\"ok\":%s,\"words\":[",ok?"true":"false");if(ok)printf("%"PRIu64,out.value);
    printf("],\"raw_words\":[%"PRIu64"],\"trace\":",out.value);
    bw_arg_trace_report();puts("}");return 0;
}
