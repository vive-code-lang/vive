// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "genesis_identity.h"
#include <stdio.h>
#include <stdlib.h>

static bool identify(FILE *file, struct vive_genesis_result *result) {
    if (fseek(file, 0, SEEK_END)) return false;
    long end = ftell(file);
    if (end < 0 || fseek(file, 0, SEEK_SET)) return false;
    size_t length = (size_t)end;
    uint8_t *block = malloc(length ? length : 1);
    if (!block) return false;

    uint8_t work[VIVE_GENESIS_WORK_BYTES] = {0};
    bool ok = fread(block, 1, length, file) == length &&
              vive_genesis_identity(block, length, work, sizeof work,
                                    (uint8_t *)result, sizeof *result);
    free(block);
    return ok;
}

static void hex(const uint8_t *bytes, size_t count) {
    for (size_t i = 0; i < count; i++) printf("%02x", (unsigned)bytes[i]);
    putchar('\n');
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s BLOCK\n", argv[0]);
        return 2;
    }
    FILE *file = fopen(argv[1], "rb");
    if (!file) {
        perror(argv[1]);
        return 1;
    }
    struct vive_genesis_result result;
    _Static_assert(sizeof result == VIVE_GENESIS_IDENTITY_BYTES, "result layout");
    bool ok = identify(file, &result);
    fclose(file);
    if (!ok) {
        fprintf(stderr, "could not read identity from %s\n", argv[1]);
        return 1;
    }

    fputs("cid_bytes ", stdout);
    hex(result.cid, sizeof result.cid);
    printf("cid_text %.*s\n", (int)sizeof result.cid_text, (const char *)result.cid_text);
    fputs("uuid_bytes ", stdout);
    hex(result.uuid, sizeof result.uuid);
    printf("docid_text %.*s\n", (int)sizeof result.docid_text, (const char *)result.docid_text);
    return 0;
}
