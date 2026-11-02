#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_dedup_work(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t*);
static int visit(uint64_t n, uint64_t shape, uint64_t mode, uint64_t spare) {
    uint64_t out = 0;
    if (!vive_dedup_work(n,shape,mode,spare,&out)) return 1;
    printf("%" PRIu64 "\n", out);
    return 0;
}
int main(int argc,char** argv) {
    if (argc==5) return visit(strtoull(argv[1],0,10),strtoull(argv[2],0,10),
                             strtoull(argv[3],0,10),strtoull(argv[4],0,10));
    uint64_t n, s, m, p;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,&n,&s,&m,&p)==4)
        if (visit(n,s,m,p)) return 1;
    return 0;
}
