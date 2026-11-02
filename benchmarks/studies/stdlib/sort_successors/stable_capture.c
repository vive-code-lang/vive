#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

bool sort_clock_begin(uint64_t ignored) { (void)ignored; return true; }
bool sort_clock_end(uint64_t ignored) { (void)ignored; return true; }
void successor_word(uint64_t value) { fwrite(&value, 8, 1, stdout); }
typedef bool (*Sort)(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_cost_word(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_cost_held(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern uint64_t stock_cost(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);

int main(int argc, char **argv) {
    if (argc != 7) return 2;
    uint64_t n=strtoull(argv[1],0,10), shape=strtoull(argv[2],0,10), first=strtoull(argv[3],0,10);
    uint64_t stop=strtoull(argv[4],0,10), held=strtoull(argv[5],0,10), halt=strtoull(argv[6],0,10);
#ifdef VIVE_SORT
    uint64_t *allocation=calloc(n+4,8), *image=allocation+1, state=UINT64_MAX;
    allocation[0]=allocation[n+3]=UINT64_C(0xa85ccdb4);
    Sort call=held?vive_cost_held:vive_cost_word;
    bool ok=call((uint8_t*)image,(n+2)*8,n,shape,first,stop,0,halt,0,&state);
    fwrite(image+2,8,n,stdout);
    int failure=!ok || state!=image[0] || allocation[0]!=UINT64_C(0xa85ccdb4) || allocation[n+3]!=UINT64_C(0xa85ccdb4);
    fprintf(stderr,"%"PRIu64" %"PRIu64"\n",state,image[1]);
    free(allocation);
    return failure;
#else
    (void)halt;
    uint64_t digest=stock_cost(n,shape,first,stop,held);
    fprintf(stderr,"%"PRIu64"\n",digest);
    return ferror(stdout)!=0;
#endif
}
