// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "update_cli.h"

int main(int argc, char **argv) {
    if (argc < 4 || argc > 6) {
        fprintf(stderr, "usage: %s VERSION DOCID MAX_PRIORITY [COMPOSITE_CID_HEX ...]\n", argv[0]);
        return 2;
    }
    const char *version = argv[1], *id = argv[2];
    uint64_t priority;
    if (!docid_text(id) || !vive_ascii_decimal((const uint8_t *)argv[3], strlen(argv[3]), UINT64_MAX, &priority)) {
        fputs("invalid document ID or maximum priority\n", stderr);
        return 2;
    }
    uint8_t heads[72];
    size_t length = 0;
    for (int i = 4; i < argc; ++i) {
        struct previous head;
        if (!parse_frame(argv[i], &head) || head.size != 36) {
            fputs("expected a 36-byte composite CID\n", stderr);
            return 2;
        }
        memcpy(heads + length, head.frame, head.size);
        length += head.size;
    }
    size_t size = 256 + strlen(version) + length;
    uint8_t *parent = malloc(size), work[136], frame[36];
    if (!parent) return 1;
    uint64_t written;
    bool ok = vive_document_delete((const uint8_t *)version, strlen(version), heads, length,
                                   priority, parent, size, work, sizeof work, frame, sizeof frame,
                                   &written);
    if (ok) {
        block("parent", frame, parent, written);
        printf("docid %s\n", id);
    } else {
        fputs("could not encode the unsigned delete\n", stderr);
    }
    free(parent);
    return ok && !ferror(stdout) ? 0 : 1;
}
