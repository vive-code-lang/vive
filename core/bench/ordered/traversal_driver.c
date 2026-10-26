#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>
extern bool vive_traverse(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_set_trace(uint64_t, uint64_t, uint64_t *);
extern bool vive_copy_trace(uint64_t, uint64_t, uint64_t, uint64_t *);

int main(void) {
    unsigned op;
    uint64_t a, b, c, d, result;
    while (scanf("%u %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &op, &a, &b, &c, &d) == 5) {
        bool ok;
        if (op == 0) ok = vive_traverse(a, b, c, d, &result);
        else if (op == 1) ok = vive_set_trace(a, b, &result);
        else ok = vive_copy_trace(a, b, c, &result);
        printf("%u %" PRIu64 "\n", ok, ok ? result : 0);
    }
    return ferror(stdin) || ferror(stdout);
}
