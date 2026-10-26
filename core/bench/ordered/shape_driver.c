#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_shape(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
int main(int argc, char **argv) {
    assert(argc == 2);
    size_t bytes = strtoull(argv[1], NULL, 10), cap = 1024 + bytes * 32;
    uint8_t *ops = malloc(bytes + 1), *out = malloc(cap);
    assert(ops && out && fread(ops, 1, bytes, stdin) == bytes);
    uint64_t n;
    assert(vive_shape(ops, bytes, out, cap, SHAPE_ENTRY, &n));
    assert(n <= cap && fwrite(out, 1, n, stdout) == n);
    free(out);
    free(ops);
}
