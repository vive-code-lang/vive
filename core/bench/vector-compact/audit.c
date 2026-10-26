#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, mask, steps, mode;
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%d",
                 &n,&mask,&steps,&mode,&denied) == 5) {
        trace_begin(denied);
        uint64_t h = 0;
        bool ok = vive_probe(n,mask,steps,mode,&h);
        trace_print(ok,h);
    }
}
