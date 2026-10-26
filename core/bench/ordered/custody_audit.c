#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    int denied;
    unsigned mode;
    while (scanf("%u%d", &mode, &denied) == 2) {
        trace_begin(denied);
        uint64_t digest = 0;
        bool ok = vive_custody(mode, &digest);
        trace_print(ok,digest);
    }
}
