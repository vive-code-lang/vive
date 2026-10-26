#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, a, b, c;
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%" SCNu64 "%" SCNu64 "%d", &n, &a, &b, &c, &denied) == 5) {
        uint64_t h = 0;
        trace_begin(denied);
        bool ok = vive_probe(n, a, b, c, &h);
        trace_print(ok, h);
    }
}
