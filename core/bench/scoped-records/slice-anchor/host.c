#include "checked.h"
#include <inttypes.h>
#include <stdio.h>

int main(void) {
    uint64_t result, start, count, index;
    if (!vive_reopen(&result) || result != 71) return 1;
    if (!vive_branch(0, &result) || result != 12) return 2;
    if (!vive_branch(1, &result) || result != 21) return 3;
    if (!vive_branch(UINT64_MAX, &result) || result != 21) return 4;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64, &start, &count, &index) == 3) {
        result = UINT64_MAX;
        if (vive_probe(start, count, index, &result)) printf("%" PRIu64 "\n", result);
        else {
            if (result != UINT64_MAX) return 5;
            puts("err");
        }
    }
    return ferror(stdin) != 0;
}
