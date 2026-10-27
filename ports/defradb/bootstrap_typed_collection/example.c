#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_typed_collection(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);

static const uint8_t text[] = {'Z', 0xc3, 0xa9, 0xe4, 0xb8, 0xad, 0xf0, 0x9f, 0x99, 0x82};
enum projection { INTEGER, BOOLEAN, IS_NULL, LENGTH, BYTE, ACCEPTED };

static bool check(unsigned stage, unsigned row, unsigned field, enum projection projection,
                  unsigned index, bool present, uint64_t expected) {
    uint8_t source[sizeof text], scratch[sizeof text] = {0};
    memcpy(source, text, sizeof source);
    uint64_t output = UINT64_MAX;
    bool ok = vive_typed_collection(source, sizeof source, scratch, sizeof scratch,
                                    stage, row, field, projection, index, &output);
    if (ok != present || output != (present ? expected : UINT64_MAX)) return false;
    for (size_t i = 0; i < sizeof source; ++i) {
        if (source[i] != '*' || scratch[i] != '*') return false;
    }
    return true;
}

int main(void) {
    for (unsigned stage = 0; stage <= 4; ++stage) {
        if (!check(stage, 0, 0, ACCEPTED, 0, true, stage != 1) ||
            !check(stage, 1, 0, INTEGER, 0, true, 0) ||
            !check(stage, 1, 0, BOOLEAN, 0, false, 0) ||
            !check(stage, 1, 1, BOOLEAN, 0, true, 1) ||
            !check(stage, 1, 2, IS_NULL, 0, false, 0) ||
            !check(stage, 1, 4, IS_NULL, 0, true, 1) ||
            !check(stage, 1, 3, BYTE, 0, true, 'Z')) return 1;
    }
    for (unsigned stage = 0; stage <= 2; ++stage) {
        size_t start = stage == 2 ? 0 : 1;
        if (!check(stage, 0, 0, INTEGER, 0, true, stage == 2 ? (uint64_t)-9 : (uint64_t)-7) ||
            !check(stage, 0, 1, BOOLEAN, 0, true, stage == 2) ||
            !check(stage, 0, 1, INTEGER, 0, false, 0) ||
            !check(stage, 0, 2, IS_NULL, 0, stage != 2, 1) ||
            !check(stage, 0, 4, IS_NULL, 0, stage == 2, 1) ||
            !check(stage, 0, 3, LENGTH, 0, true, sizeof text - start)) return 1;
        for (size_t i = start; i < sizeof text; ++i) {
            if (!check(stage, 0, 3, BYTE, i - start, true, text[i])) return 1;
        }
    }
    if (!check(3, 0, 0, INTEGER, 0, false, 0) ||
        !check(4, 0, 0, INTEGER, 0, true, 83) ||
        !check(4, 0, 3, LENGTH, 0, true, 0) ||
        !check(4, 0, 3, BYTE, 0, false, 0)) return 1;
    puts("independent typed rows, refused clone, update, delete and reuse");
    return 0;
}
