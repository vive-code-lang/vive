#include "../owned-octets/observer.h"
#include <inttypes.h>
#include <stdio.h>

#undef vv_slice_open
extern bool vive_white_scalar(uint64_t, uint64_t *);
extern bool vive_trim_span(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);

static void *owner;
static size_t length;
static uint64_t last_start, last_count;
static bool original_slice;

void *octet_alloc(void *old, size_t n) {
    if (old || owner) abort();
    owner = realloc(old, n);
    return owner;
}

void octet_free(void *ptr) {
    if (ptr != owner) abort();
    free(ptr);
    owner = NULL;
}

bool octet_open(vv_slice *out, const void *data, size_t n, uint64_t start, uint64_t count, size_t stride) {
    if (!vv_slice_open(out, data, n, start, count, stride)) return false;
    last_start = start;
    last_count = count;
    original_slice = data == owner && n == length && stride == 1 && out->len == count &&
        out->data == (count ? (const uint8_t *)owner + start : NULL);
    return true;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "domain")) {
        for (uint64_t code = 0; code <= 0x110000; ++code) {
            uint64_t yes = 99;
            bool ok = vive_white_scalar(code, &yes);
            if ((ok && yes > 1) || (!ok && yes != 99)) abort();
            putchar(ok ? 1 + (int)yes : 0);
        }
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "ends")) {
        int width;
        uint8_t bytes[4];
        while ((width = getchar()) != EOF) {
            if (!width) { putchar(0); continue; }
            if (width > 4 || fread(bytes, 1, width, stdin) != (size_t)width) abort();
            length = (size_t)width;
            uint64_t front, back;
            if (!vive_trim_span(bytes, length, 0, length, 1, &front) || owner ||
                !original_slice || last_start + front != length) abort();
            if (!vive_trim_span(bytes, length, 0, length, 2, &back) || owner ||
                !original_slice || last_start != 0 || back != front) abort();
            if (front && front != length) abort();
            putchar(1 + (front == 0));
        }
        return 0;
    }
    char hex[513];
    uint8_t input[256];
    uint64_t lo, hi, method;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %512s", &method, &lo, &hi, hex) == 4) {
        length = hex[0] == '-' ? 0 : strlen(hex) / 2;
        for (size_t i = 0; i < length; ++i) {
            char pair[3] = {hex[2*i], hex[2*i+1], 0};
            input[i] = (uint8_t)strtoul(pair, NULL, 16);
        }
        original_slice = false;
        uint64_t size = UINT64_MAX;
        bool ok = vive_trim_span(input, length, lo, hi, method, &size);
        if (owner) abort();
        if (!ok) { puts("-"); continue; }
        if (!original_slice || size != last_count) abort();
        printf("%" PRIu64 " %" PRIu64 "\n", last_start, last_count);
    }
    return 0;
}

