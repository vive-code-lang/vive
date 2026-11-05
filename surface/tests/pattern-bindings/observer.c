/* Observe eight input words and one result; language expectations live in cases.json. */
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "observer.h"

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    for (int row = 1; row < argc; ++row) {
        uint64_t inputs[8], output = UINT64_C(987654321);
        const char *cursor = argv[row];
        for (int i = 0; i < 8; ++i) {
            char *end;
            if (*cursor < '0' || *cursor > '9') return 3;
            errno = 0;
            unsigned long long value = strtoull(cursor, &end, 10);
            if (errno || value > UINT64_MAX || end == cursor) return 3;
            inputs[i] = (uint64_t)value;
            if (i < 7 ? *end != ',' : *end != '\0') return 3;
            cursor = end + (i < 7);
        }
        bool ok = vive_result(inputs[0], inputs[1], inputs[2], inputs[3],
                              inputs[4], inputs[5], inputs[6], inputs[7], &output);
        if (!ok && output != UINT64_C(987654321)) return 4;
        fputs("{\"inputs\":[", stdout);
        for (int i = 0; i < 8; ++i)
            printf("%s%" PRIu64, i ? "," : "", inputs[i]);
        printf("],\"ok\":%s,\"words\":[", ok ? "true" : "false");
        if (ok) printf("%" PRIu64, output);
        puts("],\"fault\":null}");
    }
    return 0;
}
