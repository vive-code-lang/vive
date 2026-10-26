#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static uint8_t *keys, *queries;
static size_t keys_len, queries_len;

static size_t write_key(uint8_t *out, uint32_t rank, bool wide, bool miss) {
    static const char hex[] = "0123456789abcdef";
    static const char shared[] = "scan/shared/path/";
    size_t i = 1;
    out[i++] = miss ? 'x' : 'r';
    out[i++] = '/';
    if (wide) {
        memcpy(out + i, shared, sizeof(shared) - 1);
        i += sizeof(shared) - 1;
    }
    for (int shift = 12; shift >= 0; shift -= 4) out[i++] = hex[(rank >> shift) & 15];
    for (unsigned j = 0; j <= (rank & 3); ++j) out[i++] = 'a' + ((rank + j) % 26);
    out[0] = i - 1;
    return i;
}

static void release_input(void) { free(keys); free(queries); }

bool lookup_prepare(uint64_t n, uint64_t mode) {
    if (n > 65536) return false;
    keys = malloc(32 * n + 1);
    queries = malloc(32 * n + 1);
    atexit(release_input);
    if (!keys || !queries) return false;
    for (uint32_t i = 0; i < n; ++i) {
        uint32_t rank = (i * UINT32_C(2654435761) + 109) & (n - 1);
        keys_len += write_key(keys + keys_len, i, mode & 2, false);
        queries_len += write_key(queries + queries_len, rank, mode & 2, (mode & 1) && (i % 4 == 0));
    }
    return true;
}

extern bool ENTRY(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool lookup_run(uint64_t n, uint64_t mode, uint64_t *result) {
    (void)mode;
    return ENTRY(keys, keys_len, queries, queries_len, n, result);
}
