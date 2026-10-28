#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>

bool stock_split(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
void allocation_audit_begin(void);
void allocation_audit_end(void);

int main(void) {
    uint64_t mid, li, ri, selector, result;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64, &mid, &li, &ri, &selector) == 4) {
        allocation_audit_begin();
        bool ok = stock_split(mid, li, ri, selector, &result);
        allocation_audit_end();
        if (!ok) return 1;
        printf("%" PRIu64 "\n", result);
    }
}
