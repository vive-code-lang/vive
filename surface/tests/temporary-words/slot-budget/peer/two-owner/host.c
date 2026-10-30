#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
extern bool vive_result(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
int main(void) {
    uint64_t outer, inner, mode;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64, &outer, &inner, &mode) == 3) {
        uint64_t tag = 111, payload = 222;
        bool returned = vive_result(outer, inner, mode, &tag, &payload);
        printf("%d %"PRIu64" %"PRIu64"\n", returned, tag, payload);
    }
    return ferror(stdin) != 0;
}
