/* Literal-oracle receiver: a modeled trap must leave every output untouched. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#if OUTPUTS == 1
extern bool vive_export(uint64_t,uint64_t *);
#define CALL(n,out) vive_export(n,&out[0])
#elif OUTPUTS == 2
extern bool vive_export(uint64_t,uint64_t *,uint64_t *);
#define CALL(n,out) vive_export(n,&out[0],&out[1])
#else
#error "unsupported independent fixture width"
#endif

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    char *end;uint64_t input=strtoull(argv[1],&end,10);
    if (*end) return 2;
    uint64_t output[OUTPUTS];
    for (unsigned i=0;i<OUTPUTS;i++) output[i]=UINT64_MAX-i;
    bool ok=CALL(input,output);
    if (!ok) for (unsigned i=0;i<OUTPUTS;i++) if (output[i]!=UINT64_MAX-i) return 1;
    printf("{\"ok\":%s,\"words\":[",ok?"true":"false");
    if (ok) for (unsigned i=0;i<OUTPUTS;i++) printf("%s%" PRIu64,i?",":"",output[i]);
    puts("]}");return 0;
}
