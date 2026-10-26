/* Observe the candidate transport; expected language behavior stays in Python. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#if INPUT_COUNT == 0
extern bool vive_result(uint64_t *, uint64_t *);
#else
extern bool vive_result(uint64_t, uint64_t *, uint64_t *);
#endif

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    for (int i = 1; i < argc; ++i) {
        uint64_t tag = UINT64_C(123456789), payload = UINT64_C(987654321);
#if INPUT_COUNT == 0
        bool ok = vive_result(&tag, &payload);
        fputs("{\"inputs\":[],", stdout);
#else
        uint64_t input = strtoull(argv[i], NULL, 10);
        bool ok = vive_result(input, &tag, &payload);
        printf("{\"inputs\":[%" PRIu64 "],", input);
#endif
        if (!ok && (tag != UINT64_C(123456789) || payload != UINT64_C(987654321))) return 3;
        printf("\"ok\":%s,\"words\":[", ok ? "true" : "false");
        if (ok) printf("%" PRIu64 ",%" PRIu64, tag, payload);
        puts("],\"fault\":null}");
    }
    return 0;
}
