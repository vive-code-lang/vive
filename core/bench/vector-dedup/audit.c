#include "../owned-vector/owner_trace.h"
#include "unit.c"

int main(void) {
    char hex[49];
    int denied;
    uint8_t data[24];
    while (scanf("%48s%d", hex, &denied) == 2) {
        size_t n = *hex == '-' ? 0 : strlen(hex) / 2;
        for (size_t i = 0; i < n; ++i) {
            unsigned rank;
            assert(sscanf(hex + 2*i, "%2x", &rank) == 1);
            data[i] = (uint8_t)rank;
        }
        trace_begin(denied);
        uint64_t h = 0;
        bool ok = vive_dedup(data, n, &h);
        trace_print(ok, h);
    }
}
