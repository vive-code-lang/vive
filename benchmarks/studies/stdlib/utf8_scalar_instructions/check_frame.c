#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool vive_scan(const uint8_t *, size_t, uint64_t *);
bool vive_owned(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    size_t size = strtoull(argv[1], NULL, 10);
    size_t pad = strtoull(argv[2], NULL, 10);
    bool copy = strtoull(argv[3], NULL, 10) != 0;
    uint8_t *storage = malloc(size + 8);
    uint8_t *dest = malloc(size + 1);
    if (!storage || !dest) return 1;
    uint8_t *source = storage + pad;
    if (fread(source, 1, size, stdin) != size) return 1;
    memset(dest, 0xa5, size + 1);
    uint64_t result = UINT64_MAX;
    uint8_t accepted = copy
        ? vive_owned(source, size, dest, size + 1, size / 2, 1, &result)
        : vive_scan(source, size, &result);
    fwrite(&accepted, sizeof(accepted), 1, stdout);
    fwrite(&result, sizeof(result), 1, stdout);
    fwrite(source, 1, size, stdout);
    fwrite(dest, 1, size + 1, stdout);
    free(dest);
    free(storage);
    return ferror(stdout) != 0;
}
