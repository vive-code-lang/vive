#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, mode;
    int deny_at;
    while (scanf("%" SCNu64 "%" SCNu64 "%d", &n, &mode, &deny_at) == 3) {
        trace_begin(deny_at);
        uint64_t digest = 0;
        bool ok = vive_edit(n, mode, &digest);
        trace_print(ok, digest);
    }
}
