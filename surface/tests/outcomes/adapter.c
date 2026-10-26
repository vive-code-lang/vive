/* ABI observation harness, not a generated Surface wrapper. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_outcome(uint64_t, uint64_t *, uint64_t *);
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    uint64_t input = strtoull(argv[1], NULL, 10);
    uint64_t tag = UINT64_C(123456789), payload = UINT64_C(987654321);
    bool ok = vive_outcome(input, &tag, &payload);
    if (!ok && (tag != UINT64_C(123456789) || payload != UINT64_C(987654321))) return 3;
    printf("{\"input\":%" PRIu64 ",\"ok\":%s,\"outputs\":{", input, ok ? "true" : "false");
    if (ok) printf("\"tag\":%" PRIu64 ",\"payload\":%" PRIu64, tag, payload);
    puts("},\"fault\":null}");
    return 0;
}
