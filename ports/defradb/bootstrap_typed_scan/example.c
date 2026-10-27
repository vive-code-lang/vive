#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

bool vive_typed_scan(const uint8_t *, size_t, const uint8_t *, size_t,
                     const uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

int main(void) {
    const uint8_t left[] = {0xc3, 0xa9, 0xe4, 0xb8, 0xad, 0xf0, 0x9f, 0x99, 0x82};
    const uint8_t right[] = {'e', 0xcc, 0x81};
    const uint8_t token[] = {0};
    uint8_t scratch[16] = {0};
    uint64_t answer;
    // An unlimited null query visits both the stored null and the missing slot.
    for (uint64_t ordinal = 0; ordinal < 2; ++ordinal) {
        if (!vive_typed_scan(left, sizeof left, right, sizeof right, token, 0,
                             scratch, sizeof scratch, 0, 1, 0, 0, 3, 3, 0, 0,
                             ordinal, 3, 2, 0, &answer)) return 1;
        printf("row %llu, projection present %llu\n", (unsigned long long)ordinal,
               (unsigned long long)answer);
        if (answer != 1 - ordinal) return 1;
    }
    return 0;
}
