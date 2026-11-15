// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef bool (*entry)(const uint8_t *, size_t, uint64_t, uint64_t *);

static uint64_t clock_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    void *symbol = dlsym(lib, argv[2]);
    if (!symbol) return 1;
    uint8_t data[4096];
    size_t size = strtoul(argv[3], NULL, 10);
    unsigned long calls = strtoul(argv[4], NULL, 10);
    if (size < 4 || size > sizeof(data) || calls == 0) return 2;
    if (strcmp(argv[2], "vive_packet_accept") != 0) {
        typedef bool (*compare)(uint64_t, uint64_t, uint64_t *);
        compare f = (compare)symbol;
        uint8_t xs[256], ys[256];
        uint64_t expected = 0, elapsed = 0;
        for (size_t i=0; i<256; ++i) {
            xs[i] = (i * 19) % 101; ys[i] = (i * 43) % 101;
            bool want = strcmp(argv[2], "vive_first") == 0 ? xs[i]<ys[i] : ys[i]<xs[i];
            uint64_t answer = UINT64_MAX;
            if (!f(xs[i],ys[i],&answer) || answer != want) return 1;
            expected += want * (calls / 256 + (i < calls % 256));
        }
        for (unsigned pass=0; pass<2; ++pass) {
            uint64_t sum=0, start=clock_ns();
            for (unsigned long i=0; i<calls; ++i) {
                uint64_t answer;
                if (!f(xs[i & 255],ys[i & 255],&answer)) return 1;
                sum += answer;
            }
            elapsed=clock_ns()-start;
            if (sum!=expected) return 1;
        }
        printf("%.6f\n",(double)elapsed/calls);
        dlclose(lib);
        return 0;
    }
    entry f = (entry)symbol;
    for (size_t i=0; i<sizeof(data); ++i) data[i] = (i % 13 < 5) ? 0 : (uint8_t)(i * 17 + 3);
    uint64_t expected = 0;
    for (size_t i=0; i<256; ++i) {
        size_t index = (i * 53) % (size+1);
        bool want = index+4 <= size && (data[index]|data[index+1]|data[index+2]|data[index+3]);
        uint64_t answer = UINT64_MAX;
        if (!f(data,size,index,&answer) || answer != want) return 1;
        expected += want * (calls / 256 + (i < calls % 256));
    }
    size_t positions[256];
    for (size_t i=0; i<256; ++i) positions[i] = (i * 53) % (size+1);
    uint64_t elapsed = 0;
    for (unsigned pass=0; pass<2; ++pass) {
        uint64_t sum=0, start=clock_ns();
        for (unsigned long i=0; i<calls; ++i) {
            uint64_t answer;
            if (!f(data,size,positions[i & 255],&answer)) return 1;
            sum += answer;
        }
        elapsed=clock_ns()-start;
        if (sum!=expected) return 1;
    }
    printf("%.6f\n",(double)elapsed/calls);
    dlclose(lib);
    return 0;
}
