#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_typed_inspect(uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

static const uint8_t sample[] = {'7', 0xc3, 0xa9, 0xe4, 0xb8, 0xad, 0xf0, 0x9f, 0x99, 0x82};

static bool read_field(uint64_t row, uint64_t slot, uint64_t projection,
                       uint64_t index, bool expected_ok, uint64_t expected) {
    uint8_t source[sizeof sample], scratch[sizeof sample - 1];
    uint64_t value = UINT64_MAX;
    memcpy(source, sample, sizeof source);
    memset(scratch, 0, sizeof scratch);
    bool ok = vive_typed_inspect(source, sizeof source, scratch, sizeof scratch,
                                7, sizeof scratch, row, slot, projection, index, &value);
    if (ok != expected_ok || value != (ok ? expected : UINT64_MAX)) return false;
    for (size_t i = 0; i < sizeof source; ++i) if (source[i] != '*') return false;
    for (size_t i = 0; i < sizeof scratch; ++i) if (scratch[i] != '*') return false;
    return true;
}

int main(void) {
    if (!read_field(0, 0, 0, 0, true, 7) || !read_field(1, 0, 4, 0, true, '7') ||
        !read_field(0, 1, 1, 0, true, 0) || !read_field(1, 1, 1, 0, false, 0) ||
        !read_field(0, 3, 2, 0, true, 1) || !read_field(0, 4, 2, 0, false, 0) ||
        !read_field(1, 3, 3, 0, true, 0) || !read_field(0, 2, 3, 0, false, 0)) return 1;
    for (size_t i = 0; i < sizeof sample - 1; ++i)
        if (!read_field(1, 2, 4, i, true, sample[i + 1])) return 1;
    puts("integer 7, text 7, false, zero, null, absence, empty text and copied UTF-8");
    return 0;
}
