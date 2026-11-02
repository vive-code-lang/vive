#include <stddef.h>
#include <stdint.h>
#include <string.h>

void copy_input_words(uint64_t *dst, const uint64_t *src, size_t n) {
    memcpy(dst, src, n * sizeof(*src));
}
