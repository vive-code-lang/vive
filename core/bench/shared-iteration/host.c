#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef TRACE
#include "../owned-vector/owner_trace.h"
#endif
#include "unit.c"

int main(void) {
    uint64_t a[6], sentinel = UINT64_MAX - 1;
    int denied;
    while (scanf("%" SCNu64, a) == 1) {
        for (unsigned i = 1; i < 6; ++i)
            if (scanf("%" SCNu64, a + i) != 1) return 2;
        if (scanf("%d", &denied) != 1) return 2;
        size_t cap = 24 * a[0] + 5;
        uint8_t *buf = malloc(cap + 2);
        assert(buf);
        memset(buf, 0xb9, cap + 2);
        uint64_t rows = sentinel, left = sentinel, held = sentinel;
#ifdef TRACE
        trace_begin(denied);
#endif
        bool ok = vive_walk(a[0], a[1], a[2], a[3], a[4], a[5], buf + 1, cap,
                            &rows, &left, &held);
        if (ok) assert(rows <= a[0]);
        else assert(rows == sentinel && left == sentinel && held == sentinel);
        size_t used = ok ? rows * 24 : 0;
        assert(buf[0] == 0xb9);
        for (size_t i = used + 1; i < cap + 2; ++i) assert(buf[i] == 0xb9);
        printf("%d %" PRIu64 " %" PRIu64 " %" PRIu64, ok, rows, left, held);
        for (size_t i = 0; i < used; i += 8) {
            uint64_t word = 0;
            for (unsigned j = 0; j < 8; ++j) word |= (uint64_t)buf[1+i+j] << (8*j);
            printf(" %" PRIu64, word);
        }
        free(buf);
#ifdef TRACE
        printf(" | ");
        trace_print(ok, 0);
#else
        putchar('\n');
#endif
    }
}
