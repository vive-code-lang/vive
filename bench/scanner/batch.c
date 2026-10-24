#include <stddef.h>
#include <stdint.h>

struct input { const uint8_t *data; size_t length; };
size_t colang_scan(const uint8_t *, size_t);

size_t repeat_batch(const struct input *inputs, size_t count, size_t reps) {
    size_t sum = 0;
    for (size_t rep = 0; rep < reps; ++rep)
        for (size_t i = 0; i < count; ++i)
            sum += colang_scan(inputs[i].data, inputs[i].length);
    return sum;
}
