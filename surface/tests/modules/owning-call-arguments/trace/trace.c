/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "trace.h"
#include <inttypes.h>
#include <stdio.h>
static uint64_t tags[8], count;
static bool overflow;
void bw_arg_trace_reset(void) { count=0; overflow=false; }
bool bw_arg_stamp(uint64_t tag, uint64_t *data) {
    if (count < 8) tags[count++]=tag; else overflow=true;
    *data=0; return true;
}
void bw_arg_trace_report(void) {
    printf("{\"tags\":[");
    for (uint64_t i=0; i<count; ++i) printf("%s%" PRIu64, i ? "," : "", tags[i]);
    printf("],\"overflow\":%s}", overflow ? "true" : "false");
}
