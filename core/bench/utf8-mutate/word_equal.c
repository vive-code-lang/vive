#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t mode,a,n,b,m,denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &mode,&a,&n,&b,&m,&denied)==6) {
        uint64_t result=UINT64_MAX;
        trace_begin(denied==UINT64_MAX ? -1 : (int)denied);
        bool ok=vive_word_equal(mode,a,n,b,m,&result);
        assert(count==0 && n_events==0);
        printf("%u %u %" PRIu64 "\n",ok,attempts,result);
    }
}
