#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <assert.h>
#include "unit.c"
int main(void) {
    uint64_t n, flag;
    while (scanf("%" SCNu64 " %" SCNu64, &n, &flag) == 2) {
        uint64_t output[2] = { UINT64_C(987654321), UINT64_C(987654321) };
        bool ok = vive_records(n, flag, &output[0], &output[1]);
        if (!ok) assert(output[0] == UINT64_C(987654321) && output[1] == UINT64_C(987654321));
        printf("{\"status\":\"%s\",\"value\":", ok ? "returned" : "trap");
        if (ok) printf("[%" PRIu64 ",%" PRIu64 "]", output[0], output[1]);
        else printf("null");
        printf(",\"physical_output\":[%" PRIu64 ",%" PRIu64 "]}\n", output[0], output[1]);
    }
    return 0;
}
