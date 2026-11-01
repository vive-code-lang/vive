/* Test-only ordinary-word leaf. It receives no pointer to the borrowed input. */
#include <stdbool.h>
#include <stdint.h>

unsigned vive_byte_calls;

bool vive_byte_probe(uint64_t size, uint64_t mode, uint64_t *value) {
    ++vive_byte_calls;
    *value = mode == 9 ? 10 : size;
    return mode != 0;
}
