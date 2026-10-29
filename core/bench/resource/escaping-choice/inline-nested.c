#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void ec_require(bool), ec_reset(void);
extern unsigned ec_acquired(void), ec_closed(void), ec_close_order(void);
extern size_t ec_control_aux(void), ec_outer_layout(void);
extern uint64_t ec_nested(unsigned, unsigned, uint64_t);

int main(void) {
    const uint64_t words[] = {0, 17, 1ULL << 32, UINT64_MAX - 1, UINT64_MAX};
    unsigned calls = 0, descriptors = 0;
    for (unsigned live = 0; live < 2; ++live) {
        for (unsigned arm = 0; arm < 2; ++arm) {
            for (size_t i = 0; i < sizeof(words) / sizeof(*words); ++i) {
                ec_reset();
                ec_require(ec_nested(live, arm, words[i]) == words[i]);
                unsigned count = live ? arm + 1 : 0;
                ec_require(ec_acquired() == count && ec_closed() == count);
                ec_require(ec_close_order() == (count == 2 ? 12 : count));
                descriptors += count;
                ++calls;
            }
        }
    }
    ec_require(ec_control_aux() == 0);
    void *(*volatile allocate)(size_t) = malloc;
    void *probe = allocate(1);
    ec_require(probe != NULL && ec_control_aux() == 1);
    free(probe);
    printf("%u %u %zu\n", calls, descriptors, ec_outer_layout());
}

