#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "value-results/vive_av1_sized_obu_header.h"

static uint32_t little32(FILE *file) {
    uint8_t b[4];
    if (fread(b, 1, 4, file) != 4) exit(2);
    return (uint32_t)b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    FILE *file = fopen(argv[1], "rb");
    if (!file) return 2;
    uint32_t count = little32(file), accepted = 0;
    for (uint32_t i = 0; i < count; i++) {
        uint32_t length = little32(file), ok = little32(file), span = little32(file);
        uint32_t payload = little32(file), kind = little32(file);
        uint8_t *data = malloc(length ? length : 1);
        if (fread(data, 1, length, file) != length) return 2;
        struct vive_av1_sized_obu_header_result header = vive_av1_sized_obu_header(data, length);
        if (header.ok != ok || (ok && (header.out_span != span || header.out_payload != payload || header.out_kind != kind))) return 1;
        accepted += header.ok;
        free(data);
    }
    if (fgetc(file) != EOF) return 2;
    fclose(file);
    printf("%u %u %u\n", count, accepted, count - accepted);
    return 0;
}
