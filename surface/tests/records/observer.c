#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <assert.h>
#include "unit.c"
int main(void) {
    uint64_t n, flag;
    while (scanf("%" SCNu64 " %" SCNu64, &n, &flag) == 2) {
        uint64_t output = UINT64_C(987654321);
        bool ok = vive_records(n, flag, &output);
        if (!ok) assert(output == UINT64_C(987654321));
        printf("{\"status\":\"%s\",\"value\":", ok ? "returned" : "trap");
        if (ok) printf("%" PRIu64, output); else printf("null");
        printf(",\"physical_output\":%" PRIu64 "}\n", output);
    }
    return 0;
}
