/* Runtime inputs and distinct output sentinels; no expected answers embedded. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#if INPUTS == 1
#define ARGS uint64_t
#define VALUES input[0]
#else
#define ARGS uint64_t, uint64_t
#define VALUES input[0], input[1]
#endif
#if OUTPUTS == 4
extern bool vive_outcome(ARGS, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#define RESULTS &out[0], &out[1], &out[2], &out[3]
#else
extern bool vive_outcome(ARGS, uint64_t *, uint64_t *);
#define RESULTS &out[0], &out[1]
#endif

int main(int argc, char **argv) {
    if (argc != INPUTS + 1) return 2;
    uint64_t input[INPUTS], out[OUTPUTS];
    for (unsigned i = 0; i < INPUTS; ++i) {
        char *end;
        input[i] = strtoull(argv[i+1], &end, 10);
        if (!*argv[i+1] || *end || argv[i+1][0] == '-') return 3;
    }
    for (unsigned i = 0; i < OUTPUTS; ++i) out[i] = UINT64_MAX - i;
    bool ok = vive_outcome(VALUES, RESULTS);
    if (!ok) for (unsigned i = 0; i < OUTPUTS; ++i)
        if (out[i] != UINT64_MAX - i) return 4;
    printf("{\"inputs\":[");
    for (unsigned i = 0; i < INPUTS; ++i) printf("%s%" PRIu64, i ? ",":"", input[i]);
    printf("],\"ok\":%s,\"words\":[", ok ? "true":"false");
    if (ok) for (unsigned i = 0; i < OUTPUTS; ++i) printf("%s%" PRIu64, i ? ",":"", out[i]);
    puts("],\"fault\":null}");
    return 0;
}
