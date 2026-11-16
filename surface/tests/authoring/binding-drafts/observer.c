/* Inputs only. Independent expected results live in CASES.json. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_draft_run(uint64_t, uint64_t, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    uint64_t inputs[2];
    for (unsigned i = 0; i < 2; ++i) {
        char *end;
        inputs[i] = strtoull(argv[i+1], &end, 10);
        if (!*argv[i+1] || *end || argv[i+1][0] == '-') return 3;
    }
    uint64_t output = UINT64_C(987654321);
    bool ok = vive_draft_run(inputs[0], inputs[1], &output);
    printf("{\"ok\":%s,\"words\":[", ok ? "true" : "false");
    if (ok) printf("%" PRIu64, output);
    printf("],\"raw\":%" PRIu64 "}\n", output);
    return 0;
}
