#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <valgrind/callgrind.h>

bool vive_rest_finite_float_json(uint64_t, uint8_t *, size_t, uint64_t *);
bool rest_finite_float_json(uint64_t, uint8_t *, size_t, uint64_t *);
typedef bool (*renderer)(uint64_t, uint8_t *, size_t, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    renderer render = strcmp(argv[1], "vive") == 0 ? vive_rest_finite_float_json : rest_finite_float_json;
    uint64_t inputs[4096], bits, n = 0, observed = 0;
    char expected[48];
    while (n < 4096 && scanf("%" SCNx64 " %47s", &bits, expected) == 2)
        inputs[n++] = bits;

    uint8_t out[48];
    uint64_t written;
    if (strcmp(argv[2], "render") == 0) {
        for (size_t i = 0; i < n; ++i) {
            if (!render(inputs[i], out, sizeof(out), &written)) return 1;
            printf("%016" PRIx64 " ", inputs[i]);
            fwrite(out, 1, written, stdout);
            putchar('\n');
        }
    } else {
        CALLGRIND_TOGGLE_COLLECT;
        for (size_t i = 0; i < n; ++i) {
            if (!render(inputs[i], out, sizeof(out), &written)) return 1;
            observed += written + out[written - 1];
        }
        CALLGRIND_TOGGLE_COLLECT;
        printf("%" PRIu64 " %" PRIu64 "\n", n, observed);
    }
    return 0;
}
