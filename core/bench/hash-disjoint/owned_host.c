#define VIVE_OWNER_TRACE_CAPACITY 128
#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t n, order, width, code;
    int denied;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &n, &order, &width, &code, &denied) == 5) {
        uint64_t result = UINT64_MAX;
        trace_begin(denied);
        bool ok = vive_owned_key_image(n, order, width, code, &result);
        if (!ok) assert(result == UINT64_MAX);
        trace_print(ok, result);
    }
}
