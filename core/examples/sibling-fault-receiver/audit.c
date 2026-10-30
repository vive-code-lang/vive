#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct block { void *pointer; size_t bytes; bool live; };
static struct block blocks[32];
static size_t used, releases;
static uint8_t *trace;

static void *acquire(size_t bytes) {
    void *p = malloc(bytes);
    if (!p || used == 32) abort();
    blocks[used++] = (struct block){p, bytes, true};
    return p;
}
static void *resize(void *pointer, size_t bytes) {
    if (pointer) abort();
    return acquire(bytes);
}
static void discharge(void *pointer) {
    if (!pointer) return;
    size_t i = 0;
    while (i < used && blocks[i].pointer != pointer) ++i;
    if (i == used || !blocks[i].live) abort();
    blocks[i].live = false;
    ++releases;
    uint64_t first = 0;
    if (blocks[i].bytes == sizeof first) memcpy(&first, pointer, sizeof first);
    printf("free id=%zu bytes=%zu first=%llu trace=%u,%u,%u,%u\n", i + 1,
           blocks[i].bytes, (unsigned long long)first,
           trace[0], trace[1], trace[2], trace[3]);
    free(pointer);
}
#define VV_MALLOC acquire
#define VV_REALLOC resize
#define VV_FREE discharge
#ifndef GENERATED
#define GENERATED "distinct.generated.c"
#endif
#include GENERATED

int main(void) {
    for (uint64_t mode = 0; mode != 3; ++mode) {
        uint8_t marks[4] = {0, 0, 0, 0};
        uint64_t answer = 1234567;
        trace = marks;
        used = releases = 0;
        printf("begin mode=%llu\n", (unsigned long long)mode);
        bool ok = vive_receiver(mode, marks, sizeof marks, &answer);
        printf("end mode=%llu ok=%u answer=%llu trace=%u,%u,%u,%u allocations=%zu releases=%zu\n",
               (unsigned long long)mode, ok, (unsigned long long)answer,
               marks[0], marks[1], marks[2], marks[3], used, releases);
        if (releases != used) abort();
        for (size_t i = 0; i < used; ++i) if (blocks[i].live) abort();
        if (mode == 0) {
            if (!ok || answer != 911 || marks[1] != 9 || marks[2] != 1 || marks[3] != 201) abort();
        } else if (mode == 1) {
            if (ok || answer != 1234567 || marks[1] != 9 || marks[2] != 2 || marks[3] != 202) abort();
        } else if (ok || answer != 1234567 || marks[1] || marks[2] || marks[3]) abort();
        if (marks[0] != 171) abort();
    }
}
