/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Pure scalar Result observer; no actor or resource-lifecycle observation. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
extern bool vive_fin_run(uint64_t, uint64_t *, uint64_t *);
int main(int argc,char **argv) {
    if(argc!=2 || argv[1][1] || (argv[1][0]!='0' && argv[1][0]!='1'))return 2;
    uint64_t gate=(uint64_t)(argv[1][0]-'0');
    struct {volatile uint64_t before;uint64_t tag;volatile uint64_t middle;
            uint64_t payload;volatile uint64_t after;} out={
        UINT64_C(1234605616436508552),UINT64_C(987654321),UINT64_C(72340172838076673),
        UINT64_C(123456789),UINT64_C(9833440827789222417)};
    bool ok=vive_fin_run(gate,&out.tag,&out.payload);
    if(out.before!=UINT64_C(1234605616436508552) || out.middle!=UINT64_C(72340172838076673) || out.after!=UINT64_C(9833440827789222417))return 5;
    printf("{\"ok\":%s,\"words\":[",ok?"true":"false");
    if(ok)printf("%"PRIu64",%"PRIu64,out.tag,out.payload);
    printf("],\"raw_words\":[%"PRIu64",%"PRIu64"]}\n",out.tag,out.payload);
    return 0;
}
