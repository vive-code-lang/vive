/* Matched resident history, suffix length and one consumed output per call. */
#define _POSIX_C_SOURCE 200809L
#include "vive_backptr.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void av_memcpy_backptr(uint8_t *, int, int);
extern bool vive_byte_control(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    unsigned back = (unsigned)strtoul(argv[2], NULL, 10);
    unsigned count = (unsigned)strtoul(argv[3], NULL, 10);
    unsigned runs = (unsigned)strtoul(argv[4], NULL, 10);
    static _Alignas(64) uint8_t buf[8192];
    unsigned arm = !strcmp(argv[1], "stock") ? 0 : !strcmp(argv[1], "vive") ? 1 : 2;
    if (!back || !count || back + count > sizeof buf) return 2;
    uint64_t sum = 0, written = 0;
    for (unsigned i = 0; i < back; ++i) buf[i] = (uint8_t)(i * 37 + 9);
    uint64_t begin = now();
    for (unsigned i = 0; i < runs; ++i) {
        buf[0] = (uint8_t)i;
        if (arm == 0) av_memcpy_backptr(buf + back, (int)back, (int)count);
        else if (!(arm == 1 ? vive_av_backptr : vive_byte_control)(buf, back + count, back, count, &written)) return 1;
        sum += buf[back + count - 1];
    }
    printf("%"PRIu64" %"PRIu64"\n", now()-begin, sum);
}
