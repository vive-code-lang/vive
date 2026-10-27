#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern bool vive_entry(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                       uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t *);

static uint8_t frame[4096], row[4096], scan[4097];
static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return UINT64_C(1000000000) * t.tv_sec + t.tv_nsec;
}

static bool once(unsigned mode, unsigned bank, bool verify, uint64_t *digest) {
    const unsigned width = mode == 1 ? 1024 + bank : 33 + bank;
    const unsigned components = mode == 1 ? 3 : 1;
    const unsigned pass = mode == 2;
    const unsigned count = pass ? (width + 7) / 8 : width * components;
    const unsigned extent = count + (mode != 3);
    const size_t input = width * components;
    uint64_t out = UINT64_MAX;
    if (verify) { memset(row, 0x91, sizeof row); memset(scan, 0x23, sizeof scan); }
    bool ok = vive_entry(frame, input, row, count, NULL, 0, scan, extent,
                         width, 1, components == 3 ? 0x0802 : 0x0800, pass, 0, 0, &out);
    if (ok != (mode != 3) || out != (ok ? count + 1 : UINT64_MAX)) return false;
    if (verify) {
        for (unsigned i = 0; i < sizeof row; ++i) {
            const uint8_t want = ok && i < count ? frame[pass ? 8 * i : i] : 0x91;
            if (row[i] != want) return false;
        }
        for (unsigned i = 0; i < sizeof scan; ++i) {
            const uint8_t want = !ok || i > count ? 0x23 : i ? row[i - 1] : 0;
            if (scan[i] != want) return false;
        }
    }
    *digest += out + scan[count / 2] + row[count / 2] + ok;
    return true;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    unsigned mode = strtoul(argv[1], NULL, 10), calls = strtoul(argv[2], NULL, 10);
    if (mode >= 4) return 2;
    for (unsigned i = 0; i < sizeof frame; ++i) frame[i] = (37 * i + 11) & 255;
    uint64_t digest = 0;
    for (unsigned bank = 0; bank < 16; ++bank)
        if (!once(mode, bank, true, &digest)) return 1;
    digest = 0;
    const uint64_t start = now();
    for (unsigned i = 0; i < calls; ++i)
        if (!once(mode, i & 15, false, &digest)) return 1;
    printf("%" PRIu64 " %" PRIu64 "\n", now() - start, digest);
    return 0;
}
