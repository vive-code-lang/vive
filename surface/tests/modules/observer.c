/* Independent host boundary: ordinary Result words vs unpublished trap output. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_module(uint64_t, uint64_t *, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 2 || !*argv[1] || argv[1][0] == '-') return 2;
    char *end;
    uint64_t input = strtoull(argv[1], &end, 10);
    if (*end) return 2;
    uint64_t tag = 123456789, payload = 987654321;
    bool ok = vive_module(input, &tag, &payload);
    if (!ok && (tag != 123456789 || payload != 987654321)) return 3;
    if (ok) printf("{\"status\":\"returned\",\"words\":[%" PRIu64 ",%" PRIu64 "]}\n", tag, payload);
    else puts("{\"status\":\"trap\",\"words\":[]}");
    return 0;
}
