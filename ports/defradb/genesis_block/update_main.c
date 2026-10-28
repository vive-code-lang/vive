// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "update_cli.h"

int main(int argc, char **argv) {
    if (argc != 10) {
        fprintf(stderr, "usage: %s VERSION DOCID NAME string|int VALUE FIELD_CID_HEX FIELD_PRIORITY "
                        "COMPOSITE_CID_HEX DOCUMENT_PRIORITY\n", argv[0]);
        return 2;
    }
    const char *version = argv[1], *id = argv[2];
    struct field value = {"", VIVE_GENESIS_STRING, 0, ""};
    struct previous old_field, old_parent;
    if (!docid_text(id) || !parse_field(argv + 3, &value) ||
        !parse_previous(argv[6], argv[7], &old_field) ||
        !parse_previous(argv[8], argv[9], &old_parent)) {
        fputs("invalid document ID, scalar, predecessor CID hex or priority\n", stderr);
        return 2;
    }

    size_t cap = 256 + strlen(version) + strlen(value.name) + strlen(value.text) +
                 old_field.size + old_parent.size;
    uint8_t *arena = malloc(3 * cap);
    if (!arena) return 1;
    uint8_t *field = arena + cap, *parent = field + cap, work[VIVE_DOCUMENT_WORK_BYTES];
    uint64_t field_size, parent_size;
    bool ok = vive_document_update(
        (const uint8_t *)version, strlen(version), (const uint8_t *)value.name, strlen(value.name),
        value.kind, value.number, (const uint8_t *)value.text, strlen(value.text),
        old_field.frame, old_field.size, old_field.priority,
        old_parent.frame, old_parent.size, old_parent.priority,
        arena, cap, field, cap, parent, cap, work, sizeof work, &field_size, &parent_size);
    if (ok) {
        block("field", work + VIVE_DOCUMENT_FIRST_CID, field, field_size);
        block("parent", work + VIVE_DOCUMENT_SECOND_CID, parent, parent_size);
        printf("docid %s\n", id);
    }
    free(arena);
    if (!ok) fputs("could not encode the unsigned document update\n", stderr);
    return ok && !ferror(stdout) ? 0 : 1;
}
