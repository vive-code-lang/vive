#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <valgrind/callgrind.h>
extern void *prepare_query(size_t);
extern uint64_t run_query(const void *,uint64_t);
extern void drop_query(void *);
int main(int argc,char **argv) {
    assert(argc==3);size_t n=strtoul(argv[1],NULL,10);int shape=atoi(argv[2]);
    enum { CALLS=1024 };uint64_t needles[CALLS],out[CALLS];
    size_t ranks=n?(n+3)/4:1;
    for(size_t i=0;i<CALLS;++i) {
        uint64_t hit=2*((37*i+3)%ranks);
        needles[i]=shape==0?hit:shape==1?hit+1:i%3==0?UINT64_MAX:i%3==1?hit:hit+1;
    }
    void *state=prepare_query(n);
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    for(size_t i=0;i<CALLS;++i) out[i]=run_query(state,needles[i]);
    CALLGRIND_STOP_INSTRUMENTATION;
    drop_query(state);
    for(size_t i=0;i<CALLS;++i)printf("%" PRIu64 " %" PRIu64 "\n",needles[i],out[i]);
}
