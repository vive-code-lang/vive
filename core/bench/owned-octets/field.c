#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_octet_field(const uint8_t *, size_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t *);

int main(void) {
    uint64_t start, skip, count, index, layout;
    char hex[16385];
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %" SCNu64 " %16384s", &start, &skip, &count, &index, &layout, hex) == 6) {
        uint8_t data[8192];
        size_t len = hex[0] == '-' ? 0 : strlen(hex) / 2;
        for (size_t i = 0; i < len; ++i) {
            char pair[3] = {hex[2*i], hex[2*i+1], 0};
            data[i] = (uint8_t)strtoul(pair, NULL, 16);
        }
        uint64_t value = UINT64_C(0xa501020304050607);
        bool ok = vive_octet_field(data, len, start, skip, count, index, layout, &value);
        printf("%u %" PRIu64 "\n", ok, value);
    }
    return ferror(stdin);
}
