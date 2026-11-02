#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
bool vive_boxed(uint64_t, uint64_t *);
bool vive_phantom(uint64_t, uint64_t *);
int main(void) {
    const uint64_t inputs[] = {0, 1, 37, UINT64_C(1) << 32, (UINT64_C(1) << 63) + 7, UINT64_MAX};
    for (unsigned i = 0; i < sizeof(inputs) / sizeof(inputs[0]); i++) {
        uint64_t result = 1234;
        if (!vive_boxed(inputs[i], &result) || result != inputs[i]) return 1;
        if (!vive_phantom(inputs[i], &result) || result != 0) return 2;
    }
    puts("12 selected calls matched");
}
