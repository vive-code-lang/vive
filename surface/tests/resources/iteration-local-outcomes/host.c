/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "actor.h"
#include <inttypes.h>
#include <stdio.h>
extern bool vive_iteration_report_run(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
int main(int argc,char **argv) {
    if (argc!=6) return 2;
    uint64_t v[5];
    for (unsigned i=0;i<5;++i) {
        if (argv[i+1][0]<'0' || argv[i+1][0]>'4' || argv[i+1][1]) return 2;
        v[i]=(uint64_t)(argv[i+1][0]-'0');
    }
    if (v[0]>3) return 2;
    struct { volatile uint64_t before; uint64_t tag; volatile uint64_t middle1;
             uint64_t primary; volatile uint64_t middle2; uint64_t secondary;
             volatile uint64_t after; } out={
        UINT64_C(1234605616436508552),UINT64_C(987654321),UINT64_C(72340172838076673),
        UINT64_C(123456789),UINT64_C(144680345676153346),UINT64_C(444444444),UINT64_C(9833440827789222417)};
    il_begin(v[2],v[3],v[4]);
    bool ok=vive_iteration_report_run(v[0],v[1],&out.tag,&out.primary,&out.secondary);
    if (out.before!=UINT64_C(1234605616436508552) || out.middle1!=UINT64_C(72340172838076673) || out.middle2!=UINT64_C(144680345676153346) || out.after!=UINT64_C(9833440827789222417)) return 5;
    printf("{\"ok\":%s,\"words\":[",ok ? "true":"false");
    if (ok) printf("%" PRIu64 ",%" PRIu64 ",%" PRIu64,out.tag,out.primary,out.secondary);
    printf("],\"raw_words\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64 "],\"actor\":",out.tag,out.primary,out.secondary);
    il_report(); puts("}"); return il_end() ? 0:4;
}
