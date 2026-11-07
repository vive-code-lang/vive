/* Typed byte-root observer. Policy answers live in the frozen JSON.
   Compile separately with RECORD_SCALARS=1 (run), 2 (probe), or 0 (raw leaf).
   Derived from syntax/position_observer.c; no foreign leaf or trace shim. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#ifndef RECORD_SCALARS
#error RECORD_SCALARS must be selected explicitly
#endif
#ifndef RECORD_OUTPUTS
#define RECORD_OUTPUTS 3
#endif

#if RECORD_SCALARS == 1 && RECORD_OUTPUTS == 2
#define RESULT_WORDS 2
extern bool vive_record_run(const uint8_t *, size_t, uint64_t,
                            uint64_t *, uint64_t *);
static bool invoke(const uint8_t *data, size_t count, const uint64_t in[2],
                   uint64_t *const out[3]) {
    return vive_record_run(data, count, in[0], out[0], out[1]);
}
#elif RECORD_SCALARS == 1 && RECORD_OUTPUTS == 3
#define RESULT_WORDS 3
extern bool vive_record_run(const uint8_t *, size_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *);
static bool invoke(const uint8_t *data, size_t count, const uint64_t in[2],
                   uint64_t *const out[3]) {
    return vive_record_run(data, count, in[0], out[0], out[1], out[2]);
}
#elif RECORD_SCALARS == 2
#if RECORD_OUTPUTS != 3
#error probe requires three output words
#endif
#define RESULT_WORDS 3
extern bool vive_record_probe(const uint8_t *, size_t, uint64_t, uint64_t,
                              uint64_t *, uint64_t *, uint64_t *);
static bool invoke(const uint8_t *data, size_t count, const uint64_t in[2],
                   uint64_t *const out[3]) {
    return vive_record_probe(data, count, in[0], in[1], out[0], out[1], out[2]);
}
#elif RECORD_SCALARS == 0
#define RESULT_WORDS 1
extern bool vive_record_leaf(const uint8_t *, size_t, uint64_t *);
static bool invoke(const uint8_t *data, size_t count, const uint64_t in[2],
                   uint64_t *const out[3]) {
    (void)in;
    return vive_record_leaf(data, count, out[0]);
}
#else
#error RECORD_SCALARS must be 0, 1, or 2
#endif

#if RECORD_SCALARS > 0
static bool word(const char *text, uint64_t *value) {
    if (!*text) return false;
    uint64_t number = 0;
    for (const unsigned char *p = (const unsigned char *)text; *p; ++p) {
        if (*p < '0' || *p > '9') return false;
        unsigned digit = *p - '0';
        if (number > (UINT64_MAX - digit) / 10) return false;
        number = number * 10 + digit;
    }
    *value = number;
    return true;
}
#endif

static int nibble(unsigned char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static bool same_input(const uint8_t *data, const char *hex, size_t count) {
    for (size_t i = 0; i < count; ++i)
        if (data[i] != (unsigned)(16 * nibble(hex[2*i]) + nibble(hex[2*i+1])))
            return false;
    return true;
}

static void reset_outputs(uint64_t output[3]) {
    for (unsigned i = 0; i < 3; ++i) output[i] = UINT64_MAX - i;
}

static bool unchanged_outputs(const uint64_t output[3]) {
    for (unsigned i = 0; i < 3; ++i)
        if (output[i] != UINT64_MAX - i) return false;
    return true;
}

static void words(const uint64_t output[3]) {
    putchar('[');
    for (unsigned i = 0; i < RESULT_WORDS; ++i)
        printf("%s%" PRIu64, i ? "," : "", output[i]);
    putchar(']');
}

enum host_kind { HOST_NULL_INPUT, HOST_NULL_OUT, HOST_MISALIGNED, HOST_ALIAS,
                 HOST_INPUT_OVERLAP };

static bool host_case(const char *name, enum host_kind *kind,
                      unsigned *first, unsigned *second) {
    if (!strcmp(name, "null-input")) { *kind = HOST_NULL_INPUT; return true; }
    for (unsigned i = 0; i < RESULT_WORDS; ++i) {
        char expected[40];
        const char *prefix[] = {"null-out-", "misaligned-out-", "input-overlap-"};
        const enum host_kind kinds[] = {HOST_NULL_OUT, HOST_MISALIGNED, HOST_INPUT_OVERLAP};
        for (unsigned j = 0; j < 3; ++j) {
            snprintf(expected, sizeof(expected), "%s%u", prefix[j], i);
            if (!strcmp(name, expected)) { *kind = kinds[j]; *first = i; return true; }
        }
        for (unsigned j = i + 1; j < RESULT_WORDS; ++j) {
            snprintf(expected, sizeof(expected), "alias-%u-%u", i, j);
            if (!strcmp(name, expected)) {
                *kind = HOST_ALIAS; *first = i; *second = j; return true;
            }
        }
    }
    return false;
}

int main(int argc, char **argv) {
    bool host = argc > 1 && !strcmp(argv[1], "host");
#if RECORD_SCALARS == 1 && RECORD_OUTPUTS == 2
    if (host) return 2; /* No two-output malformed-host contract is claimed. */
#endif
    if ((!host && (argc != 4 + RECORD_SCALARS || strcmp(argv[1], "observe"))) ||
        (host && argc != 4)) return 2;
    const char *placement = argv[argc - 1];
    if (strcmp(placement, "left") && strcmp(placement, "right")) return 2;
    const char *hex = host ? "0107" : argv[2];
    size_t chars = strlen(hex), count = chars / 2;
    if (chars % 2) return 2;
    for (size_t i = 0; i < chars; ++i) if (nibble(hex[i]) < 0) return 2;
    uint64_t in[2] = {0, 0};
    enum host_kind kind = HOST_NULL_INPUT;
    unsigned first = 0, second = 0;
    if (host) {
        if (!host_case(argv[2], &kind, &first, &second)) return 2;
#if RECORD_SCALARS == 1
        in[0] = 1;                 /* Same request as frozen B03. */
#elif RECORD_SCALARS == 2
        in[0] = 1; in[1] = 1;     /* Same request as frozen B13. */
#endif
    } else {
#if RECORD_SCALARS > 0
        for (unsigned i = 0; i < RECORD_SCALARS; ++i)
            if (!word(argv[3 + i], &in[i])) return 2;
#endif
    }
    long measured = sysconf(_SC_PAGESIZE);
    if (measured <= 0 || (uintmax_t)measured > SIZE_MAX / 3) return 3;
    size_t page = (size_t)measured;
    if (page % _Alignof(uint64_t) || count > page || page < sizeof(uint64_t)) return 3;
    uint8_t *region = mmap(NULL, 3 * page, PROT_NONE,
                           MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED) return 3;
    int status = 3;
    if (mprotect(region + page, page, PROT_READ | PROT_WRITE)) goto finish;
    uint8_t *data = region + (!strcmp(placement, "left") ? page : 2 * page - count);
    for (size_t i = 0; i < count; ++i)
        data[i] = (uint8_t)(16 * nibble(hex[2*i]) + nibble(hex[2*i+1]));
    if (mprotect(region + page, page, PROT_READ)) goto finish;
    uint64_t output[3], baseline[3];
    uint64_t *out[3] = {&output[0], &output[1], &output[2]};
    reset_outputs(output);
    if (!host) {
        bool ok = invoke(data, count, in, out);
#if RECORD_SCALARS == 1 && RECORD_OUTPUTS == 2
        if (output[2] != UINT64_MAX - 2) { status = 4; goto finish; }
#endif
        if (!ok && !unchanged_outputs(output)) { status = 4; goto finish; }
        if (!same_input(data, hex, count)) { status = 5; goto finish; }
        printf("{\"ok\":%s,\"words\":", ok ? "true" : "false");
        if (ok) words(output); else fputs("[]", stdout);
        puts(",\"trace\":[]}");
        status = 0;
        goto finish;
    }

    /* Host controls require an ordinary publishing baseline in this process.
       Run only against the unchanged values provider, never a fault variant. */
    if (!invoke(data, count, in, out)) { status = 7; goto finish; }
    if (!same_input(data, hex, count)) { status = 5; goto finish; }
    memcpy(baseline, output, sizeof(baseline));
    reset_outputs(output);
    _Alignas(uint64_t) unsigned char arena[32], saved[32];
    memset(arena, 0xa5, sizeof(arena));
    memcpy(saved, arena, sizeof(arena));
    const uint8_t *actual = data;
    switch (kind) {
    case HOST_NULL_INPUT: actual = NULL; break;
    case HOST_NULL_OUT: out[first] = NULL; break;
    case HOST_MISALIGNED:
        /* Integer-to-pointer conversion selects this Linux ABI test address;
           the observer never dereferences it as a uint64_t. */
        out[first] = (uint64_t *)(uintptr_t)(arena + 1); break;
    case HOST_ALIAS: out[second] = out[first]; break;
    case HOST_INPUT_OVERLAP: {
        uintptr_t address = (uintptr_t)data;
        address -= address % _Alignof(uint64_t);
        if (address > (uintptr_t)(region + 2 * page) - sizeof(uint64_t))
            address = (uintptr_t)(region + 2 * page) - sizeof(uint64_t);
        /* The aligned word stays in the readable page and intersects input,
           including right placement with a two-byte, unaligned root. */
        if (address < (uintptr_t)(region + page) ||
            address > (uintptr_t)(region + 2 * page) - sizeof(uint64_t)) goto finish;
        out[first] = (uint64_t *)address;
        break;
    }
    }
    bool ok = invoke(actual, count, in, out);
    if (!unchanged_outputs(output) || memcmp(arena, saved, sizeof(arena))) {
        status = 4; goto finish;
    }
    if (!same_input(data, hex, count)) { status = 5; goto finish; }
    if (ok) { status = 6; goto finish; }
    printf("{\"kind\":\"host\",\"case\":\"%s\",\"placement\":\"%s\","
           "\"baseline_ok\":true,\"baseline_words\":", argv[2], placement);
    words(baseline);
    puts(",\"ok\":false,\"unchanged_outputs\":true,\"unchanged_input\":true}");
    status = 0;
finish:
    if (munmap(region, 3 * page)) status = 3;
    if (status) fprintf(stderr, "byte-record observer failure %d\n", status);
    return status;
}
