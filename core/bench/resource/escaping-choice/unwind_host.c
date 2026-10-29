#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void ec_require(bool);
extern void ec_reset(void);
extern unsigned ec_acquired(void), ec_closed(void), ec_close_order(void);

#define CHOICE_MAX_BLOCKS 3
#include "allocations.h"
#define VV_MALLOC(bytes) choice_allocate(NULL, (bytes))
#include "unwind_generated.c"

int main(void) {
    unsigned cases = 0;
    for (unsigned arm = 0; arm < 2; ++arm) {
        for (unsigned edge = 0; edge < 2; ++edge) {
            int setup_requests = arm ? 2 : 1;
            int total_requests = setup_requests + (int)edge;
            for (denied = -1; denied < total_requests; ++denied) {
                uint8_t trace[] = {1, 2, 3};
                attempts = frees = 0;
                free_order = 0;
                ec_reset();
                bool ok = vive_unwind_choice(arm, 317, edge, trace, sizeof trace);
                ec_require(!ok && !blocks[0] && !blocks[1] && !blocks[2]);
                ec_require(ec_acquired() == (arm == 0) && ec_closed() == ec_acquired());
                ec_require(attempts == (denied < 0 ? total_requests : denied + 1));
                ec_require(frees == (denied < 0 ? attempts : denied));
                if (denied >= 0 && denied < setup_requests) {
                    ec_require(trace[0] == 1 && trace[1] == 2 && trace[2] == 3);
                    ec_require(free_order == (unsigned)denied);
                } else {
                    bool fault = edge && denied < 0;
                    ec_require(trace[0] == 161 + arm);
                    ec_require(trace[1] == (fault ? 226 : 2));
                    ec_require(trace[2] == (fault ? 3 : 195));
                    unsigned ordinary_order = arm ? 21 : 1;
                    unsigned fault_order = arm ? 231 : 12;
                    ec_require(free_order == (fault ? fault_order : ordinary_order));
                }
                printf("%u %u %d 3 %u %u %u %d %d %u %u %u %u\n", arm, edge, denied,
                       trace[0], trace[1], trace[2], attempts, frees, free_order,
                       ec_acquired(), ec_closed(), ec_close_order());
                ++cases;
            }
        }
    }
    for (unsigned arm = 0; arm < 2; ++arm) {
        for (unsigned size = 0; size < 2; ++size) {
            uint8_t trace[] = {1, 2, 3};
            denied = -1;
            attempts = frees = 0;
            free_order = 0;
            ec_reset();
            ec_require(!vive_unwind_choice(arm, 317, 1, trace, size));
            ec_require(trace[0] == (size ? 161 + arm : 1) && trace[1] == 2 && trace[2] == 3);
            ec_require(attempts == (int)(1 + arm + size) && frees == attempts);
            unsigned order = arm ? (size ? 231 : 21) : (size ? 12 : 1);
            ec_require(free_order == order);
            ec_require(ec_acquired() == (arm == 0) && ec_closed() == ec_acquired());
            printf("%u 1 -1 %u %u %u %u %d %d %u %u %u %u\n", arm, size,
                   trace[0], trace[1], trace[2], attempts, frees, free_order,
                   ec_acquired(), ec_closed(), ec_close_order());
            ++cases;
        }
    }
    return cases == 16 ? 0 : 1;
}
