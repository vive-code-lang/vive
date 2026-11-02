#include <dlfcn.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t calls;
static uint64_t skip;
static FILE *trace;
static void *target;

__attribute__((constructor)) static void open_trace(void) {
    skip = strtoull(getenv("TRACE_SKIP"), NULL, 10);
    trace = fopen(getenv("TRACE_OUT"), "w");
    void *library = dlopen(getenv("TRACE_LIB"), RTLD_NOW | RTLD_LOCAL);
    if (!trace || !library)
        abort();
    target = dlsym(library, getenv("TRACE_SYMBOL"));
    if (!target)
        abort();
}

__attribute__((destructor)) static void close_trace(void) {
    FILE *counter = fopen(getenv("TRACE_COUNT"), "w");
    fprintf(counter, "%" PRIu64 "\n", calls);
    fclose(counter);
    fclose(trace);
}

static void write_bytes(const uint8_t *bytes, size_t length) {
    static const char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < length; ++i) {
        fputc(hex[bytes[i] >> 4], trace);
        fputc(hex[bytes[i] & 15], trace);
    }
}

typedef bool (*WavPack)(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
typedef bool (*Compare)(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);

bool trace_wavpack(const uint8_t *bytes, size_t length, uint64_t position, uint64_t gaps,
                   uint64_t *complete, uint64_t *flags, uint64_t *next) {
    bool accepted = ((WavPack)target)(bytes, length, position, gaps, complete, flags, next);
    if (calls++ >= skip) {
        fprintf(trace, "%zu\t%" PRIu64 "\t%" PRIu64 "\t%d\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t",
                length, position, gaps, accepted, *complete, *flags, *next);
        write_bytes(bytes, length);
        fputc('\n', trace);
    }
    return accepted;
}

bool trace_key(const uint8_t *left, size_t left_size, const uint8_t *right, size_t right_size, uint64_t *order) {
    bool accepted = ((Compare)target)(left, left_size, right, right_size, order);
    if (calls++ >= skip) {
        write_bytes(left, left_size);
        fputc('\t', trace);
        write_bytes(right, right_size);
        fprintf(trace, "\t%d\t%" PRIu64 "\n", accepted, *order);
    }
    return accepted;
}
