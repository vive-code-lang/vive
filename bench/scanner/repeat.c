#include <stddef.h>
#include <stdint.h>

size_t colang_scan(const uint8_t *, size_t);

size_t repeat_scan(const uint8_t *data, size_t length, size_t reps) {
    size_t sum = 0;
    for (size_t i = 0; i < reps; ++i) sum += colang_scan(data, length);
    return sum;
}
