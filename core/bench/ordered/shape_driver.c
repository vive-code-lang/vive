#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

extern bool vive_shape(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);

bool vive_byte_trace(const uint8_t *ops, size_t bytes, uint8_t *out, size_t cap, uint64_t *n) {
    return vive_shape(ops, bytes, out, cap, SHAPE_ENTRY, n);
}
