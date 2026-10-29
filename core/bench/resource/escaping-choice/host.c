#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void ec_require(bool);
extern void ec_reset(void);
extern unsigned ec_acquired(void), ec_closed(void), ec_close_order(void);

static int denied, attempts, frees;
static size_t requested[2];
static void *blocks[2];

#ifndef CONTROL
static void *choice_allocate(void *old, size_t bytes) {
    ec_require(!old && attempts < 2);
    int i = attempts++;
    requested[i] = bytes;
    if (i == denied) return NULL;
    blocks[i] = malloc(bytes);
    ec_require(blocks[i] != NULL);
    return blocks[i];
}

static void choice_free(void *ptr) {
    if (!ptr) return;
    int i = blocks[0] == ptr ? 0 : 1;
    ec_require(blocks[i] == ptr);
    blocks[i] = NULL;
    ++frees;
    free(ptr);
}

#define VV_REALLOC choice_allocate
#define VV_FREE choice_free
#include "generated.c"
#else
extern bool vive_escape_two(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern size_t ec_control_layout(unsigned);
extern size_t ec_control_aux(void);
#endif

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "layout") == 0) {
#ifdef CONTROL
        printf("%zu %zu %zu\n", ec_control_layout(0), ec_control_layout(1), ec_control_layout(2));
#else
        printf("%zu %zu %zu\n", sizeof(CARRIER), _Alignof(CARRIER), sizeof(vv_buffer));
#endif
        return 0;
    }
    uint64_t a, b, x, y;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d", &a, &b, &x, &y, &denied) == 5) {
        const uint64_t sentinel = UINT64_MAX;
        uint64_t result = sentinel;
        ec_reset();
        attempts = frees = 0;
        requested[0] = requested[1] = 0;
        bool ok = vive_escape_two(a, b, x, y, &result);
#ifdef CONTROL
        ec_require(ec_control_aux() == 0);
#endif
        ec_require(!blocks[0] && !blocks[1] && ec_acquired() == ec_closed());
        printf("%d %" PRIu64 " %d %d %zu %zu %u %u %u\n",
               ok, result, attempts, frees, requested[0], requested[1],
               ec_acquired(), ec_closed(), ec_close_order());
    }
    return ferror(stdin) != 0;
}
