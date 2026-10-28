#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

extern bool vive_word_product(uint64_t, uint64_t, uint64_t *, uint64_t *);
extern bool vive_product_high(uint64_t, uint64_t, uint64_t *);
extern bool vive_product_low(uint64_t, uint64_t, uint64_t *);

int main(void) {
    uint64_t a, b;
    while (scanf("%" SCNu64 " %" SCNu64, &a, &b) == 2) {
        uint64_t slots[4] = {17, 23, 29, 31};
        uint64_t hi, lo;
        assert(vive_word_product(a, b, &slots[1], &slots[2]));
        assert(vive_product_high(a, b, &hi));
        assert(vive_product_low(a, b, &lo));
        assert(slots[0] == 17 && slots[3] == 31);
        assert(hi == slots[1] && lo == slots[2]);
        printf("%" PRIu64 " %" PRIu64 "\n", hi, lo);
    }
}
