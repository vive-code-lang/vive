#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, spare, op, index;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &spare, &op, &index, &denied) == 5) {
        trace_begin(denied);
        uint64_t h = 0;
        bool ok = vive_shift(n,spare,op,index,&h);
        trace_print(ok,h);
    }
}
