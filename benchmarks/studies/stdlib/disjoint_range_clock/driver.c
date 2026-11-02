#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern uint64_t total_ns;
extern bool vive_ranges(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern uint64_t stock_ranges(size_t,size_t,size_t,size_t,size_t,size_t,uint64_t);
int main(int argc, char **argv) {
    assert(argc == 9);
    uint64_t v[8];
    for (unsigned i=0; i<8; ++i) v[i]=strtoull(argv[i+1], NULL, 10);
    uint64_t digest=0;
    for (uint64_t i=0; i<v[7]; ++i) {
        uint64_t h;
#ifdef VIVE_RANGE
        assert(vive_ranges(v[0],v[1],v[2],v[3],v[4],v[5],v[6],&h));
#else
        h=stock_ranges(v[0],v[1],v[2],v[3],v[4],v[5],v[6]);
#endif
        digest+=h;
    }
    printf("%" PRIu64 " %" PRIu64 "\n", digest, total_ns);
}
