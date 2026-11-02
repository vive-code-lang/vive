#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t attempts, requested, released;
static int denied;

static bool allow(size_t size) {
    requested += size;
    return (int)attempts++ != denied;
}
void *observed_malloc(size_t size) {
    return allow(size) ? malloc(size) : NULL;
}
void *observed_calloc(size_t n, size_t size) {
    return allow(n * size) ? calloc(n, size) : NULL;
}
void *observed_realloc(void *ptr, size_t size) {
    return allow(size) ? realloc(ptr, size) : NULL;
}
void observed_free(void *ptr) {
    released += ptr != NULL;
    free(ptr);
}
extern bool vive_empty_map_region(uint64_t, uint64_t, uint64_t, uint64_t *);
int main(void) {
    uint64_t mode, key, value, result;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %d", &mode, &key, &value, &denied) == 4) {
        attempts = requested = released = 0;
        result = 0;
        bool ok = vive_empty_map_region(mode, key, value, &result);
        printf("%u %" PRIu64 " %zu %zu %zu\n", ok, result, attempts, requested, released);
    }
}
