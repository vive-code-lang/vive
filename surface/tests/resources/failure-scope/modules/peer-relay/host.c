#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void ec_require(bool), ec_reset(void);
extern unsigned ec_acquired(void), ec_closed(void), ec_close_order(void);
extern unsigned sc_opens(void), sc_releases(void);
extern void sc_configure(unsigned, unsigned, unsigned);
extern const char *sc_events(void);

#include "allocations.h"
#include "generated.c"

int main(void) {
    uint64_t a, b, x, y, flow;
    unsigned open_ordinal, release_mask, variant;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d %u %u %u",
                 &a, &b, &x, &y, &flow, &denied, &open_ordinal, &release_mask, &variant) == 9) {
        uint64_t tag = UINT64_MAX, payload = UINT64_MAX;
        ec_reset(); sc_configure(open_ordinal, release_mask, variant);
        attempts = frees = 0; free_order = 0;
        requested[0] = requested[1] = 0;
        bool returned = vive_observe(a, b, x, y, flow, &tag, &payload);
        ec_require(!blocks[0] && !blocks[1] && ec_acquired() == ec_closed());
        printf("%d %" PRIu64 " %" PRIu64 " %d %d %zu %zu %u %u %u %u %u %s\n",
               returned, tag, payload, attempts, frees, requested[0], requested[1],
               ec_acquired(), ec_closed(), ec_close_order(), sc_opens(), sc_releases(), sc_events());
    }
    return ferror(stdin) != 0;
}
