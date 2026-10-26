#include "../owned-vector/owner_trace.h"
#include "unit.c"

/* Read native-endian records from the test generator. The owner tracer checks
   original payload identities and requires each live allocation to be freed. */
int main(void) {
    uint64_t keys_len, query_len, offset, width, reserve;
    int64_t denied;
    while (fread(&keys_len, sizeof keys_len, 1, stdin) == 1) {
        assert(fread(&query_len, sizeof query_len, 1, stdin) == 1);
        assert(fread(&offset, sizeof offset, 1, stdin) == 1);
        assert(fread(&width, sizeof width, 1, stdin) == 1);
        assert(fread(&reserve, sizeof reserve, 1, stdin) == 1);
        assert(fread(&denied, sizeof denied, 1, stdin) == 1);
        uint8_t *keys = malloc(keys_len + 1), *query = malloc(query_len + 1);
        assert(keys && query && fread(keys, 1, keys_len, stdin) == keys_len);
        assert(fread(query, 1, query_len, stdin) == query_len);
        uint64_t result = 0;
        trace_begin((int)denied);
#ifdef RAW_HASH
        bool ok = vive_probe(query, query_len, offset, width, &result);
#else
        bool ok = vive_probe(keys, keys_len, query, query_len, offset, width, reserve, &result);
#endif
        assert(count == 0);
        printf("%d %" PRIu64 " %u ", ok, result, attempts);
        if (!query_len) putchar('-');
        for (uint64_t i = 0; i < query_len; ++i) printf("%02x", query[i]);
        putchar('\n');
        free(query);
        free(keys);
    }
}
