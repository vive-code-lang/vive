#pragma once
#include <stddef.h>
#include <stdint.h>

typedef struct { int code; } Key;

static inline const Key *key_at(const char *data, size_t n) {
    static const Key keys[] = {{0}, {1}, {2}};
    return n == 1 && (unsigned char)*data < 3 ? &keys[(unsigned char)*data] : NULL;
}

#define KEY_CODE(k) ((k)->code)
#define KEY_CLEAR(dst, n) do { if (n) (dst)[0] = 0; } while (0)
static inline int key_match(uint64_t n, const Key *k) { return n == (unsigned)k->code ? 0 : -1; }
static inline long key_offset(int code) { return code == 2 ? -1 : code; }
static inline double native_echo(double x) { return x; }

typedef unsigned long long Count;
static inline int unpack(uint8_t *dst, Count *written, const uint8_t *src, size_t *used) {
    size_t n = *used ? *used - 1 : 0;
    if (n > *written) n = *written;
    for (size_t i = 0; i < n; ++i) dst[i] = src[i + 1];
    *written = n;
    *used = *used ? n + 1 : 0;
    return *used && n == src[0] ? 0 : -1;
}
