#define VIVE_OWNER_TRACE_CAPACITY 256
#include "../../owned-vector/owner_trace.h"

#include "unit.c"

int main(void) {
    uint64_t kind, n, first, width;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64, &kind,&n,&first,&width)==4) {
        uint64_t out[260], written = UINT64_MAX;
        memset(out, 255, sizeof(out));
        trace_begin(-1);
        assert(vive_range_frame(kind,n,first,width,(uint8_t *)(out+1),(n+2)*8,&written));
        assert(!count && written==n+1 && out[0]==UINT64_MAX && out[n+2]==UINT64_MAX);
        for (size_t i=1; i<=written; ++i) printf("%"PRIu64" ",out[i]);
        putchar('|');
        for (unsigned i=0; i<n_events; ++i) printf(" %u",events[i].attempt);
        putchar('\n');
    }
}
