#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#ifdef PROFILE
#include <valgrind/callgrind.h>
#endif

#ifdef STOCK_MODE
extern bool stock_history(uint64_t,uint64_t,uint64_t,size_t,uint64_t,uint64_t *);
#define HISTORY(n,s,c,r,out) stock_history(STOCK_MODE,n,s,c,r,out)
#else
extern bool vive_history(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
#define HISTORY(n,s,c,r,out) vive_history(n,s,c,r,out)
#endif

int main(void) {
    uint64_t n,seed,cap,reserve,result;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,&n,&seed,&cap,&reserve)==4) {
#ifdef PROFILE
        CALLGRIND_START_INSTRUMENTATION;
        CALLGRIND_ZERO_STATS;
#endif
        bool ok=HISTORY(n,seed,cap,reserve,&result);
#ifdef PROFILE
        CALLGRIND_STOP_INSTRUMENTATION;
#endif
        if (!ok) return 1;
        printf("%" PRIu64 "\n",result);
    }
}
