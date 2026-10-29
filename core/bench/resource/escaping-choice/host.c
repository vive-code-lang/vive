#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void ec_require(bool);
extern void ec_reset(void);
extern unsigned ec_acquired(void), ec_closed(void), ec_close_order(void);

#include "allocations.h"

#ifndef CONTROL
#include "generated.c"
#else
extern bool vive_escape_two(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern size_t ec_control_layout(unsigned);
extern size_t ec_control_aux(void);
#endif

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "layout") == 0) {
#ifdef CONTROL
        printf("%zu %zu %zu\n", ec_control_layout(0), ec_control_layout(1), ec_control_layout(2));
#else
        printf("%zu %zu %zu\n", sizeof(CARRIER), _Alignof(CARRIER), sizeof(vv_buffer));
#endif
        return 0;
    }
    uint64_t a, b, x, y;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d", &a, &b, &x, &y, &denied) == 5) {
        const uint64_t sentinel = UINT64_MAX;
        uint64_t result = sentinel;
        ec_reset();
        attempts = frees = 0;
        free_order = 0;
        requested[0] = requested[1] = 0;
        bool ok = vive_escape_two(a, b, x, y, &result);
#ifdef CONTROL
        ec_require(ec_control_aux() == 0);
#endif
        ec_require(!blocks[0] && !blocks[1] && ec_acquired() == ec_closed());
        printf("%d %" PRIu64 " %d %d %zu %zu %u %u %u\n",
               ok, result, attempts, frees, requested[0], requested[1],
               ec_acquired(), ec_closed(), ec_close_order());
    }
    return ferror(stdin) != 0;
}
