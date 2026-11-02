/* Reproduce each native FFVHuff length table with the original checked standalone planner. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool vive_avcodec_huffman_lengths(uint8_t *, size_t, const uint8_t *, size_t,
                                 uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                 uint8_t *, size_t, uint64_t, uint64_t);

int main(int argc, char **argv)
{
    if (argc != 2)
        return 2;
    FILE *input = fopen(argv[1], "rb");
    if (!input)
        return 2;
    uint32_t header[2];
    size_t tables = 0, symbols = 0;
    while (fread(header, sizeof(header), 1, input)) {
        size_t n = header[0], nodes = 2 * n;
        uint8_t *freq = malloc(8 * n), *expected = malloc(n), *length = malloc(n);
        uint8_t *heap = malloc(16 * n), *parents = malloc(4 * nodes);
        uint8_t *map = malloc(2 * n), *levels = malloc(nodes);
        uint16_t native_one = 1;
        if (fread(freq, 8, n, input) != n || fread(expected, 1, n, input) != n)
            return 3;
        if (!vive_avcodec_huffman_lengths(length, n, freq, 8 * n, heap, 16 * n,
                                         parents, 4 * nodes, map, 2 * n, levels, nodes,
                                         header[1], *(uint8_t *)&native_one == 0) ||
            memcmp(length, expected, n) != 0) {
            fprintf(stderr, "checked length mismatch at table %zu (%zu symbols)\n", tables, n);
            return 4;
        }
        ++tables;
        symbols += n;
        free(levels); free(map); free(parents); free(heap); free(length); free(expected); free(freq);
    }
    fclose(input);
    printf("{\"matched_tables\":%zu,\"matched_symbol_lengths\":%zu}\n", tables, symbols);
    return tables ? 0 : 5;
}
