#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t reserve,n,holes,refill;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &reserve,&n,&holes,&refill,&denied)==5) {
        trace_begin(denied);
        uint64_t h=0;
#ifdef CAP_ONLY
        bool ok=vive_capacity(reserve,&h);
#else
        bool ok=vive_hash_trace(reserve,n,holes,refill,&h);
#endif
        trace_print(ok,h);
    }
}
