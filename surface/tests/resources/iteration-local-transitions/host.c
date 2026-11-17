/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Additive copy of iteration-local-owners/host.c: select callback fault before entry; Result ABI, two sentinels and three canaries unchanged. */
#include "actor-fault.h"
#include <inttypes.h>
#include <stdio.h>
extern bool vive_iteration_run(uint64_t, uint64_t, uint64_t *, uint64_t *);
int main(int argc,char **argv) {
    if (argc!=7) return 2;
    uint64_t v[6];
    for (unsigned i=0;i<6;++i) {
        if (argv[i+1][0]<'0' || argv[i+1][0]>'4' || argv[i+1][1]) return 2;
        v[i]=(uint64_t)(argv[i+1][0]-'0');
    }
    if (v[0]>3 || v[1]>3 || v[5]>2) return 2;
    struct { volatile uint64_t before; uint64_t tag; volatile uint64_t middle;
             uint64_t payload; volatile uint64_t after; } out={
        UINT64_C(1234605616436508552),UINT64_C(987654321),UINT64_C(72340172838076673),
        UINT64_C(123456789),UINT64_C(9833440827789222417)};
    il_begin(v[2],v[3],v[4]); il_fault(v[5]);
    bool ok=vive_iteration_run(v[0],v[1],&out.tag,&out.payload);
    if (out.before!=UINT64_C(1234605616436508552) || out.middle!=UINT64_C(72340172838076673) || out.after!=UINT64_C(9833440827789222417)) return 5;
    printf("{\"ok\":%s,\"words\":[",ok ? "true":"false");
    if (ok) printf("%" PRIu64 ",%" PRIu64,out.tag,out.payload);
    printf("],\"raw_words\":[%" PRIu64 ",%" PRIu64 "],\"actor\":",out.tag,out.payload);
    il_report(); puts("}"); return il_end() ? 0:4;
}
