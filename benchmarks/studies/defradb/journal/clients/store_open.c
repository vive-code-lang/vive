#include "store.h"
#include <stdio.h>
#include <valgrind/callgrind.h>

static void field(const uint8_t *data, uint64_t size) {
    fwrite(&size, sizeof size, 1, stdout);
    if (size) fwrite(data, 1, size, stdout);
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    CALLGRIND_START_INSTRUMENTATION;
    bool open = natural_store_open(argv[1]);
    CALLGRIND_STOP_INSTRUMENTATION;
    if (!open) return 3;
    uint64_t count = natural_store_count();
    fwrite(&count, sizeof count, 1, stdout);
    uint8_t key[40];
    FILE *keys = fopen(argv[2], "rb");
    if (!keys) return 4;
    while (fread(key, 1, 36, keys) == 36) {
        size_t size;
        const uint8_t *data = natural_store_body(key, 36, &size);
        if (!data) return 5;
        field(data, size);
    }
    fclose(keys);
    keys = fopen(argv[3], "rb");
    if (!keys) return 4;
    while (fread(key, 1, 40, keys) == 40) {
        size_t ordinal;
        const uint8_t *cid = natural_store_head(key, &ordinal);
        if (!cid) return 6;
        field(cid, 36);
    }
    fclose(keys);
    return !natural_store_close();
}
