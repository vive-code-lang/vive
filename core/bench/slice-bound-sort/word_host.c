#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef PROFILE
#include <valgrind/callgrind.h>
#endif
static bool only_sort;
static void start(void) {
#ifdef PROFILE
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
#endif
}
static void stop(void) {
#ifdef PROFILE
    CALLGRIND_STOP_INSTRUMENTATION;
#endif
}
bool sort_clock_begin(uint64_t point) { (void)point; if(only_sort)start(); return true; }
bool sort_clock_end(uint64_t point) { (void)point; if(only_sort)stop(); return true; }
extern bool vive_sort_case(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
int main(void) {
    uint64_t n,cut,half,shape,digest;
    only_sort=getenv("VIVE_SORT_ONLY")!=NULL;
    while(scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,&n,&cut,&half,&shape)==4) {
        digest=0;
        if(!only_sort)start();
        bool ok=vive_sort_case(n,cut,half,shape,&digest);
        if(!only_sort)stop();
        printf("%u %" PRIu64 "\n",ok,digest);
    }
}
