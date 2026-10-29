#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#ifdef PROFILE
#include <valgrind/callgrind.h>
#endif
extern bool vive_sort_case(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
int main(void) {
    uint64_t n,cut,half,shape,digest;
    while(scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,&n,&cut,&half,&shape)==4) {
        digest=0;
#ifdef PROFILE
        CALLGRIND_START_INSTRUMENTATION;
        CALLGRIND_ZERO_STATS;
#endif
        bool ok=vive_sort_case(n,cut,half,shape,&digest);
#ifdef PROFILE
        CALLGRIND_STOP_INSTRUMENTATION;
#endif
        printf("%u %" PRIu64 "\n",ok,digest);
    }
}
