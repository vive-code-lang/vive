#include "owner_trace.h"
#include "unit.c"
int main(void) {
    uint64_t k, v, via, retry, h;
    int deny;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d", &k,&v,&via,&retry,&deny)==5) {
        trace_begin(deny);
        h=0;
        bool ok=vive_first_owned_hash(k,v,via,retry,&h);
        trace_print(ok,h);
    }
}
