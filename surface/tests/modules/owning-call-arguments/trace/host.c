/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "writer_actor.h"
#include "trace.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdint.h>
extern bool vive_trace_run(uint64_t, uint64_t, uint64_t, uint64_t *);
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    uint64_t input[3];
    for (unsigned i=0; i<3; ++i) {
        if ((argv[i+1][0]!='0' && argv[i+1][0]!='1') || argv[i+1][1]) return 2;
        input[i]=(uint64_t)(argv[i+1][0]-'0');
    }
    struct { volatile uint64_t before; uint64_t value; volatile uint64_t after; }
        out={UINT64_C(1234605616436508552),UINT64_C(987654321),UINT64_C(9833440827789222417)};
    bw_actor_begin(0); bw_arg_trace_reset();
    bool ok=vive_trace_run(input[0],input[1],input[2],&out.value);
    if (out.before!=UINT64_C(1234605616436508552) || out.after!=UINT64_C(9833440827789222417)) return 5;
    printf("{\"ok\":%s,\"words\":[",ok ? "true" : "false");
    if (ok) printf("%" PRIu64,out.value);
    printf("],\"raw_words\":[%" PRIu64 "],\"actor\":",out.value);
    bw_actor_report(); printf(",\"trace\":"); bw_arg_trace_report(); puts("}");
    return bw_actor_end() ? 0 : 4;
}
