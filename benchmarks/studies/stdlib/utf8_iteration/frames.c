#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_iterate(const uint8_t *, size_t, uint8_t *, size_t, size_t, size_t,
                         uint64_t, uint64_t, uint64_t *);

int main(int argc, char **argv) {
    assert(argc == 4);
    size_t size = strtoull(argv[1], NULL, 10);
    uint64_t direction = strtoull(argv[2], NULL, 10);
    uint64_t family = strtoull(argv[3], NULL, 10);
    size_t capacity = 16 * size + 1;
    uint8_t *input = malloc(size ? size : 1);
    uint8_t *output = malloc(capacity);
    assert(input && output && fread(input, 1, size, stdin) == size);
    memset(output, 0xa5, capacity);
    uint64_t count;
    assert(vive_iterate(input, size, output, capacity, 0, size, direction, family, &count));
    assert(fwrite(&count, sizeof count, 1, stdout) == 1);
    assert(fwrite(output, 1, capacity, stdout) == capacity);
    free(output);
    free(input);
}
