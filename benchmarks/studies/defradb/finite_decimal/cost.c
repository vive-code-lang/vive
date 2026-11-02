#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <valgrind/callgrind.h>

bool vive_rest_finite_float_json(uint64_t, uint8_t*, size_t, uint64_t*);
bool rest_finite_float_json(uint64_t, uint8_t*, size_t, uint64_t*);
typedef bool (*renderer)(uint64_t, uint8_t*, size_t, uint64_t*);

int main(int argc, char **argv) {
    uint64_t inputs[4096], bits, seen = 0, n = 0, observed = 0;
    char token[48];
    if (argc != 2) return 2;
    renderer render = strcmp(argv[1], "vive") == 0 ? vive_rest_finite_float_json : rest_finite_float_json;
    while (scanf("%" SCNx64 " %47s", &bits, token) == 2 && n < 4096) {
        if (strcmp(token, "-") && seen++ % 49 == 0) inputs[n++] = bits;
    }
    if (n < 4000) return 2;
    uint8_t out[48];
    CALLGRIND_TOGGLE_COLLECT;
    for (size_t i = 0; i < n; ++i) {
        uint64_t written;
        if (!render(inputs[i], out, sizeof(out), &written)) return 1;
        observed += written + out[written - 1];
    }
    CALLGRIND_TOGGLE_COLLECT;
    printf("%" PRIu64 " %" PRIu64 "\n", n, observed);
    return 0;
}
