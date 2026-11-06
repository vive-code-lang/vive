// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef bool (*reader)(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);

static uint64_t elapsed(struct timespec start, struct timespec stop) {
    return (uint64_t)(stop.tv_sec - start.tv_sec) * 1000000000 + stop.tv_nsec - start.tv_nsec;
}

static int sample(const char *path, const char *symbol, unsigned long count) {
    void *lib = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    reader read = (reader)dlsym(lib, symbol);
    if (!read) return 1;
    uint8_t bytes[256];
    for (unsigned i = 0; i < sizeof(bytes); i++) bytes[i] = (uint8_t)(i * 13 + 7);
    uint64_t expected = 0;
    for (unsigned at = 0; at < sizeof(bytes); at++) {
        uint64_t value = UINT64_MAX, width = UINT64_MAX;
        bool ok = read(bytes, sizeof(bytes), at, &value, &width);
        if (at + 4 > sizeof(bytes)) {
            if (ok || value != UINT64_MAX || width != UINT64_MAX) return 1;
        } else {
            uint64_t word = bytes[at] | ((uint64_t)bytes[at+1] << 8)
                          | ((uint64_t)bytes[at+2] << 16) | ((uint64_t)bytes[at+3] << 24);
            if (!ok || value != word || width != 4) return 1;
            expected += (word + 4) * (count / 256 + (at < count % 256));
        }
    }
    uint64_t warm = 0;
    for (unsigned long i = 0; i < count; i++) {
        uint64_t value, width;
        if (read(bytes, sizeof(bytes), i & 255, &value, &width)) warm += value + width;
    }
    if (warm != expected) return 1;
    struct timespec a,b;
    uint64_t sum = 0;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (unsigned long i = 0; i < count; i++) {
        uint64_t value, width;
        if (read(bytes, sizeof(bytes), i & 255, &value, &width)) sum += value + width;
    }
    clock_gettime(CLOCK_MONOTONIC, &b);
    if (sum != expected) return 1;
    printf("%.6f\n", (double)elapsed(a,b)/count);
    dlclose(lib);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4 || (argc - 1) % 3) return 2;
    for (int i = 1; i < argc; i += 3) {
        if (sample(argv[i], argv[i+1], strtoul(argv[i+2], NULL, 10))) return 1;
    }
    return 0;
}
