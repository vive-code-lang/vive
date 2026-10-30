#include "../owned-vector/owner_trace.h"
#include "auto.c"

int main(void) {
    uint64_t result = 0;
    trace_begin(-1);
    bool ok = vive_auto_close(&result);
    trace_print(ok, result);
}
