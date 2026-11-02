#include "UNIT_C"
#include <assert.h>

void *prepare(uint64_t n, uint64_t reserve, uint64_t prune) {
    TABLE_TYPE *map = malloc(sizeof *map);
    assert(map && BUILD(n, reserve, prune, map) == 1);
    return map;
}

int scan(void *state, uint64_t pattern, uint64_t limit, uint8_t *data, size_t cap,
         uint64_t *rows, uint64_t *left, uint64_t *held) {
    vv_mutbytes out = {data, cap};
    return CONSUME(state, pattern, limit, 0, &out, rows, left, held);
}

void release_map(void *state) { free(state); }
