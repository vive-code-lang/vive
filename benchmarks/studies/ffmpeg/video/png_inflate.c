// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <zlib.h>

enum { ROW = 512 * 4 + 1, HEIGHT = 384 };
typedef struct { unsigned frozen, calls; } Allocations;

static void fail(const char *message) { fprintf(stderr, "%s\n", message); exit(1); }
static voidpf allocate(voidpf opaque, uInt count, uInt size) {
    Allocations *a = opaque;
    if (a->frozen) { ++a->calls; return NULL; }
    return calloc(count, size);
}
static void release(voidpf opaque, voidpf value) { (void)opaque; free(value); }
static uint8_t *load(const char *name, size_t *size) {
    FILE *f = fopen(name, "rb");
    if (!f || fseek(f, 0, SEEK_END)) fail("open fixture");
    *size = (size_t)ftell(f);
    rewind(f);
    uint8_t *p = malloc(*size);
    if (!p || fread(p, 1, *size, f) != *size || fclose(f)) fail("read fixture");
    return p;
}
static uint64_t nanos(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) fail("clock");
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
static void rows(z_stream *s, uint8_t *idat, size_t bytes, uint8_t *crow, const uint8_t *expected) {
    s->next_in = idat; s->avail_in = (uInt)bytes; s->next_out = crow; s->avail_out = ROW;
    unsigned y = 0; int status = Z_OK;
    while (status != Z_STREAM_END && s->avail_in) {
        status = inflate(s, Z_PARTIAL_FLUSH);
        if (status != Z_OK && status != Z_STREAM_END) fail("inflate");
        if (!s->avail_out) {
            if (y == HEIGHT || (expected && memcmp(crow, expected + (size_t)y * ROW, ROW)))
                fail("filtered PNG row differs");
            ++y; s->next_out = crow; s->avail_out = ROW;
        }
    }
    if (status != Z_STREAM_END || y != HEIGHT || s->total_out != (size_t)HEIGHT * ROW)
        fail("incomplete PNG filtered image");
}
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    unsigned rounds = (unsigned)strtoul(argv[3], NULL, 10);
    size_t n, raw_size;
    uint8_t *idat = load(argv[1], &n), *raw = load(argv[2], &raw_size);
    if (raw_size != (size_t)HEIGHT * ROW) fail("unexpected PNG fixture size");
    uint8_t storage[ROW + 80]; uint8_t *crow = storage + 15;
    Allocations a = {0}; z_stream stream = {0};
    stream.zalloc = allocate; stream.zfree = release; stream.opaque = &a;
    if (inflateInit(&stream) != Z_OK) fail("inflate initialization");
    rows(&stream, idat, n, crow, raw);
    a.frozen = 1;
    for (unsigned i = 0; i < 12; ++i) {
        if (inflateReset(&stream) != Z_OK) fail("inflate reset");
        rows(&stream, idat, n, crow, raw);
    }
    printf("check %s %zu %zu %u %u\n", zlibVersion(), n, raw_size, HEIGHT, a.calls);
    for (unsigned i = 0; i < rounds; ++i) {
        if (inflateReset(&stream) != Z_OK) fail("inflate reset");
        uint64_t start = nanos();
        rows(&stream, idat, n, crow, NULL);
        printf("sample %u %llu\n", i, (unsigned long long)(nanos() - start));
    }
    if (a.calls || inflateEnd(&stream) != Z_OK) fail("warm allocation or inflate shutdown");
    free(idat); free(raw); return 0;
}
