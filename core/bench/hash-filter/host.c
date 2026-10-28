#include <inttypes.h>
#include <stdio.h>
#ifdef AUDIT
#define VIVE_OWNER_TRACE_CAPACITY 4096
#include "../owned-vector/owner_trace.h"
#include "observed.c"
#else
#include "pristine.c"
#endif

int main(void) {
    uint64_t cap,n,holes,pred,limit,refill,report,result;
    int d;
    while(scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                &cap,&n,&holes,&pred,&limit,&refill,&report,&d)==8) {
#ifdef AUDIT
        trace_begin(d);mode=pred;limit_count=limit;
        open_count=before_attempt=end_attempt=original_count=expected_calls=calls=taken=max_chain=interior=head_only=tail_only=0;
        expected_removed=expected_visited=removed_mask=visited_mask=0;pending=false;
#endif
        result=0;
        bool ok=vive_hash_filter(cap,n,holes,pred,limit,refill,report,&result);
#ifdef AUDIT
        printf("%u %u %u %u %u %u %u %u %u %" PRIu64 " %" PRIu64 "|",open_count,before_attempt,end_attempt,calls,taken,max_chain,head_only,interior,tail_only,removed_mask,visited_mask);
        trace_print(ok,result);
#else
        printf("%u %" PRIu64 "\n",ok,result);
#endif
    }
}
