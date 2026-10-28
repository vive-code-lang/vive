#include <inttypes.h>
#include <stdio.h>
#ifdef OBSERVE
#define VIVE_OWNER_TRACE_CAPACITY 16384
#include "../owned-vector/owner_trace.h"
#include "observed.c"
#else
#include "pristine.c"
#endif

int main(void) {
    uint64_t n,spare,refill,base;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",&n,&spare,&refill,&base,&denied)==5) {
        uint64_t digest=0;
#ifdef OBSERVE
        trace_begin(denied);
        phases=0; before_attempt=box_attempt=back_attempt=0;
        input_n=n; input_spare=spare;
#endif
        bool ok=vive_boxed(n,spare,refill,base,&digest);
#ifdef OBSERVE
        printf("%u %u %u %u|",phases,before_attempt,box_attempt,back_attempt);
        trace_print(ok,digest);
#else
        printf("%u %" PRIu64 "\n",ok,digest);
#endif
    }
}
