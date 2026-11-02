#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* An RSTM coefficient record carries its little-endian u32 offset at byte four. */
static uint32_t offset(const uint8_t *row) {
    return (uint32_t)row[4] | ((uint32_t)row[5] << 8) |
           ((uint32_t)row[6] << 16) | ((uint32_t)row[7] << 24);
}
int sort_offsets(const void *left, const void *right) {
    const uint32_t a = offset(left), b = offset(right);
    return (a > b) - (a < b);
}
bool vive_record_compare(const uint8_t *a, size_t an, const uint8_t *b, size_t bn, uint64_t *out) {
    if (an != 8 || bn != 8) return false;
    *out = (uint64_t)(sort_offsets(a, b) + 1);
    return true;
}
