#include "observer.h"
#include <inttypes.h>
#include <stdio.h>

#undef vv_slice_open
#define LIMIT 300

extern bool vive_octet_text(const uint8_t *, size_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
extern bool vive_octet_raw(const uint8_t *, size_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
extern bool vive_octet_convert(uint64_t, uint64_t *);

static uint8_t source[LIMIT], output[LIMIT + 2];
static uint8_t *owned;
static size_t length, attempts, opened, empty, released, denied;

void *octet_alloc(void *old, size_t size) {
    ++attempts;
#ifdef OCTET_STRING_CAPACITY
    size_t capacity = (length + 7) & ~(size_t)7;
#else
    size_t capacity = length;
#endif
    if (old || size != capacity) abort();
    if (denied) return NULL;
    owned = realloc(old, size);
    return owned;
}

void octet_free(void *p) {
    if (p) {
        if (p != owned || memcmp(p, source, length)) abort();
        ++released;
        owned = NULL;
    }
    free(p);
}

bool octet_open(vv_slice *out, const void *data, size_t len, uint64_t start, uint64_t count, size_t stride) {
    bool ok = vv_slice_open(out, data, len, start, count, stride);
    if (!ok) return false;
    if (data != owned || stride != 1 || len != length || out->len != count) abort();
    if (count ? out->data != owned + start : out->data != NULL) abort();
    ++opened;
    empty += !count;
    return true;
}

int main(void) {
    unsigned mode;
    uint64_t lo, hi;
    size_t cap;
    char hex[2 * LIMIT + 1];
    while (scanf("%u %" SCNu64 " %" SCNu64 " %zu %zu %600s", &mode, &lo, &hi, &cap, &denied, hex) == 6) {
        length = hex[0] == '-' ? 0 : strlen(hex) / 2;
        if (cap > LIMIT || length > LIMIT) abort();
        for (size_t i = 0; i < length; ++i) {
            char pair[3] = {hex[2*i], hex[2*i+1], 0};
            source[i] = (uint8_t)strtoul(pair, NULL, 16);
        }
        memset(output, 0xa5, cap+2);
        attempts = opened = empty = released = 0;
        uint64_t written = UINT64_MAX;
        bool ok = mode == 2 ? vive_octet_convert(lo, &written)
            : mode == 1 ? vive_octet_raw(source, length, lo, hi, output+1, cap, &written)
            : vive_octet_text(source, length, lo, hi, output+1, cap, &written);
        if (owned) abort();
        printf("%u %" PRIu64 " ", ok, written);
        for (size_t i = 0; i < cap+2; ++i) printf("%02x", output[i]);
        printf(" %zu %zu %zu %zu\n", attempts, opened, empty, released);
    }
    return ferror(stdin);
}
