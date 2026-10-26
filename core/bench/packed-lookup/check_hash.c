#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern uint64_t HASH(const uint8_t *, size_t);

int main(void) {
    uint64_t n;
    while (fread(&n, sizeof n, 1, stdin) == 1) {
        uint8_t *key = malloc(n + 1);
        assert(key && fread(key, 1, n, stdin) == n);
        printf("%" PRIu64 "\n", HASH(key,n));
        free(key);
    }
}
