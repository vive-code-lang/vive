/* Observe the candidate transport; expected language behavior stays in Python. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#if INPUT_COUNT == 0
extern bool vive_result(uint64_t *, uint64_t *);
#elif INPUT_COUNT == 1
extern bool vive_result(uint64_t, uint64_t *, uint64_t *);
#elif INPUT_COUNT == 2
extern bool vive_result(uint64_t, uint64_t, uint64_t *, uint64_t *);
#else
#error Unsupported fixture arity
#endif

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    for (int i = 1; i < argc; ++i) {
        uint64_t tag = UINT64_C(123456789), payload = UINT64_C(987654321);
#if INPUT_COUNT == 0
        bool ok = vive_result(&tag, &payload);
        fputs("{\"inputs\":[],", stdout);
#elif INPUT_COUNT == 1
        uint64_t input = strtoull(argv[i], NULL, 10);
        bool ok = vive_result(input, &tag, &payload);
        printf("{\"inputs\":[%" PRIu64 "],", input);
#else
        char *end;
        uint64_t first = strtoull(argv[i], &end, 10);
        if (*end != ',') return 4;
        uint64_t second = strtoull(end + 1, &end, 10);
        if (*end) return 4;
        bool ok = vive_result(first, second, &tag, &payload);
        fputs("{", stdout);
        printf("\"inputs\":[%" PRIu64 ",%" PRIu64 "],", first, second);
#endif
        if (!ok && (tag != UINT64_C(123456789) || payload != UINT64_C(987654321))) return 3;
        printf("\"ok\":%s,\"words\":[", ok ? "true" : "false");
        if (ok) printf("%" PRIu64 ",%" PRIu64, tag, payload);
        puts("],\"fault\":null}");
    }
    return 0;
}
