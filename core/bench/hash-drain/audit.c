#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    unsigned cap, count, holes, take, refill;
    int denied;
    while (scanf("%u %u %u %u %u %d", &cap, &count, &holes, &take, &refill, &denied) == 6) {
        uint64_t result = 0;
        trace_begin(denied);
        bool ok = vive_hash_drain(cap, count, holes, take, refill, &result);
        trace_print(ok, result);
    }
}
