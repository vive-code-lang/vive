#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    uint64_t mode, seed, branch;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64, &mode, &seed, &branch) == 3) {
        trace_begin(-1);
        uint64_t result = 0;
        bool ok = vive_vacancy_probe(mode, seed, branch, &result);
        trace_print(ok, result);
    }
    return 0;
}
