#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t a, b, op, limit;
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%d",
                 &a, &b, &op, &limit, &denied) == 5) {
        trace_begin(denied);
        uint64_t h = 0;
        bool ok = vive_set_trace(a,b,op,limit,&h);
        trace_print(ok,h);
    }
}
