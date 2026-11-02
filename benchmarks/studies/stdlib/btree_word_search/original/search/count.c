#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t probes,nodes;
extern bool vive_bound_sweep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
int main(int argc,char **argv) {
    if (argc!=4) return 2;
    uint64_t h;
    if (!vive_bound_sweep(strtoull(argv[1],NULL,10),strtoull(argv[2],NULL,10),
                          strtoull(argv[3],NULL,10),0,&h)) return 1;
    printf("%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",h,nodes,probes);
}
