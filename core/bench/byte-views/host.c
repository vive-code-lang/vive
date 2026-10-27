#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_exercise(const uint8_t *left, size_t left_len, uint64_t index,
                   uint8_t *dst, size_t dst_len, const uint8_t *right, size_t right_len,
                   uint8_t *second, size_t second_len, uint64_t value, uint64_t mode,
                   uint64_t *result);

bool vive_reborrow(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_guarded_byte(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_shared_refusal(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

int main(void) {
    uint8_t reused[] = {13, 128, 255};
    uint64_t sum = UINT64_MAX;
    assert(vive_guarded_byte(reused, 3, 1, &sum) && sum == 128);
    assert(vive_guarded_byte(NULL, 0, UINT64_MAX, &sum) && sum == 0);
    assert(vive_shared_refusal(reused, 3, 1, 2, &sum) && sum == 383);
    assert(!vive_shared_refusal(reused, 3, 1, 3, &sum) && sum == 383);
    assert(vive_reborrow(reused, sizeof reused, 1, &sum) && sum == 256 && reused[1] == 42);
    assert(!vive_reborrow(reused, sizeof reused, 3, &sum) && sum == 256);
    uint8_t data[] = {0, 255, 10, 11, 12, 13};
    uint64_t result = UINT64_MAX;
    assert(vive_exercise(NULL, 0, 0, NULL, 0, NULL, 0, NULL, 0, 0, 0, &result) && result == 0);

    /* Aliased reads and adjacent writable ranges, ordered both ways. */
    for (uint64_t i = 0; i < 2; ++i) {
        uint64_t value = 255 - data[i];
        assert(vive_exercise(data, 2, i, data + 4, 2, data, 2, data + 2, 2, value, 1, &result));
        assert(result == 6 * data[i] + value && data[4 + i] == value && data[2 + i] == value);
    }
    result = UINT64_MAX;
    assert(!vive_exercise(data, 2, UINT64_MAX, data + 2, 2, data, 2, data + 4, 2, 3, 1, &result));
    assert(!vive_exercise(data, 2, 0, data + 2, 2, data, 2, data + 4, 2, 256, 1, &result));
    assert(result == UINT64_MAX && data[2] == 255 && data[4] == 255);

    /* A later refused store or a fault preserves the earlier successful store. */
    assert(!vive_exercise(data, 2, 1, data + 2, 2, data, 2, NULL, 0, 41, 1, &result));
    assert(data[3] == 41 && result == UINT64_MAX);
    assert(!vive_exercise(data, 2, 1, data + 2, 2, data, 2, data + 4, 2, 42, 2, &result));
    assert(data[3] == 42 && data[5] == 0 && result == UINT64_MAX);

    /* Invalid host ranges are rejected before the first store. */
    assert(!vive_exercise(data, 2, 0, data + 1, 2, data, 2, data + 4, 2, 99, 1, &result));
    assert(!vive_exercise(data, 2, 0, data + 2, 2, data, 2, data + 3, 2, 99, 1, &result));
    assert(!vive_exercise(data, 2, 0, data + 2, 2, NULL, 1, data + 4, 2, 99, 0, &result));
    assert(!vive_exercise((const uint8_t *)(uintptr_t)UINTPTR_MAX, 2, 0, NULL, 0,
                          NULL, 0, NULL, 0, 99, 0, &result));
    assert(!vive_exercise(data, 2, 0, data + 2, 2, data, 2, data + 4, 2, 99, 1, NULL));
    assert(data[1] == 255 && data[2] == 255 && data[3] == 42 && result == UINT64_MAX);
    uint8_t *result_bytes = (uint8_t *)&result;
    assert(!vive_exercise(result_bytes + 1, 1, 0, data + 2, 2, data, 2, data + 4, 2, 99, 1, &result));
    assert(!vive_exercise(data, 2, 0, result_bytes + 7, 1, data, 2, data + 4, 2, 99, 1, &result));
    assert(result == UINT64_MAX && data[2] == 255 && data[4] == 255);
}
