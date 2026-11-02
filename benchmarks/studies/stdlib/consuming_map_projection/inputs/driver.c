#include <assert.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>

extern void *prepare(uint64_t n, uint64_t reserve, uint64_t prune);
extern int scan(void *map, uint64_t fork, uint64_t limit, uint8_t *out, size_t capacity,
                uint64_t *rows, uint64_t *left, uint64_t *held);
extern void release_map(void *map);

int main(int argc, char **argv) {
    assert(argc == 6);
    uint64_t n = strtoull(argv[1], 0, 10), reserve = strtoull(argv[2], 0, 10);
    uint64_t prune = strtoull(argv[3], 0, 10), fork = strtoull(argv[4], 0, 10);
    uint64_t limit = strtoull(argv[5], 0, 10);
    size_t capacity = 24*n+5;
    uint8_t *out = malloc(capacity+2);
    memset(out, 0xb9, capacity+2);
    void *map = prepare(n,reserve,prune);
    assert(map);
    uint64_t rows=0, left=0, held=0;
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    int status = scan(map,fork,limit,out+1,capacity,&rows,&left,&held);
    CALLGRIND_STOP_INSTRUMENTATION;
    assert(status == 1 && rows <= n);
    printf("1 %" PRIu64 " %" PRIu64 " %" PRIu64, rows,left,held);
    for (size_t i=0; i<3*rows; i++) {
        uint64_t value;
        memcpy(&value,out+1+8*i,8);
        printf(" %" PRIu64,value);
    }
    putchar('\n');
    assert(out[0]==0xb9);
    for (size_t i=24*rows+1; i<capacity+2; i++) assert(out[i]==0xb9);
    release_map(map);
    free(out);
}
