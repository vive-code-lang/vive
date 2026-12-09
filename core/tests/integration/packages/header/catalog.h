#pragma once
#include <stddef.h>
#include <stdint.h>

typedef struct { int code; } Key;
typedef void (*Action)(Key *);
static inline void key_deliver(Key *item, Action handler) { handler(item); }
#define KEY_SET(k, n) ((k)->code = (int)(n))

static inline const Key *key_at(const char *data, size_t n) {
    static const Key keys[] = {{0}, {1}, {2}};
    return n == 1 && (unsigned char)*data < 3 ? &keys[(unsigned char)*data] : NULL;
}

typedef struct { const Key *key; } Cursor;
#define CATALOG_VERSION 0
static inline const Key *default_key(void) {
    static const Key key = {2};
    return &key;
}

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

typedef int64_t Delta;
static inline const Key *rank_key(Delta *delta, const uint8_t *src, size_t *used,
                                  uint32_t base, double *half) {
    const Key *key = key_at((const char *)src, *used ? 1 : 0);
    *delta = key ? (Delta)key->code - base : 0;
    *used = key ? 1 : 0;
    *half = (double)*delta / 2;
    return key;
}

static inline int key_step(ptrdiff_t *left, Key **cursor, Key **key, const char **label) {
    if (*left <= 0) {
        *left = -1;
        *cursor = *key = NULL;
        *label = NULL;
        return 0;
    }
    --*left;
    *key = (*cursor)++;
    *label = (*key)->code ? "marked" : NULL;
    return -1;
}

#define COPY_ITEM(item) (item)

// The handler reaches the same edited item through the host.
#define REFRESH_ITEM(item, fn) ((void (*)(void))(uintptr_t)(fn))()

typedef struct { unsigned count; const Key *key; } Match;
static inline int key_info(const Key *key, Match *result) {
    if (!key) return 0;
    result->count = 1;
    result->key = key;
    return 1;
}
