#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_alternate(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static bool reaches(uint64_t start, uint64_t limit, uint64_t expected) {
    uint64_t result = 0;
    return vive_alternate(NULL, 0, NULL, 0, start, limit, &result) && result == expected;
}

int main(void) {
    return !(reaches(31, UINT32_MAX, UINT32_MAX) &&
             reaches(UINT32_MAX, UINT64_MAX, UINT64_MAX) &&
             reaches(UINT64_MAX, 0, UINT64_MAX));
}
