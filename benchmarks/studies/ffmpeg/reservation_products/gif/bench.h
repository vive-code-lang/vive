#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t nanos(void) {
    struct timespec value;
    clock_gettime(CLOCK_MONOTONIC_RAW, &value);
    return (uint64_t)value.tv_sec * UINT64_C(1000000000) + value.tv_nsec;
}

static uint32_t read_u32(FILE *input) {
    uint8_t b[4];
    if (fread(b, 1, sizeof(b), input) != sizeof(b))
        exit(2);
    return (uint32_t)b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24;
}

static void emit_length(uint32_t size) {
    uint8_t b[] = {size, size >> 8, size >> 16, size >> 24};
    fwrite(b, 1, sizeof(b), stdout);
}
