#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t a, b, c;
    int denial;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %d", &a, &b, &c, &denial) == 4) {
        trace_begin(denial);
        uint64_t h = 0;
        bool ok = vive_held(a,b,c,&h);
        trace_print(ok,h);
    }
}
