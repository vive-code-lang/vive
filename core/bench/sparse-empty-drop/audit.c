#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    unsigned cap, mask, mode;
    int deny;
    while (scanf("%u %u %u %d", &cap,&mask,&mode,&deny) == 4) {
        uint64_t result = 0;
        trace_begin(deny);
        bool ok = vive_drop_slots(cap,mask,mode,&result);
        trace_print(ok,result);
    }
}
