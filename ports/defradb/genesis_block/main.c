// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "cli.h"

static bool parse_genesis_field(char **args, struct field *field) {
    if (strcmp(args[1], "counter") != 0) return parse_field(args, field);
    field->name = args[0];
    field->kind = VIVE_GENESIS_COUNTER;
    return parse_i64(args[2], &field->number);
}

int main(int argc, char **argv) {
    if (argc != 5 && argc != 8) {
        fprintf(stderr, "usage: %s COLLECTION_VERSION NAME string|int|counter VALUE [NAME string|int|counter VALUE]\n", argv[0]);
        return 2;
    }
    size_t count = argc == 8 ? 2 : 1;
    struct field a = {"", VIVE_GENESIS_STRING, 0, ""};
    struct field b = a;
    if (!parse_genesis_field(argv + 2, &a) || (count == 2 && !parse_genesis_field(argv + 5, &b))) {
        fputs("expected a string, signed 64-bit integer or integer counter\n", stderr);
        return 2;
    }

    const char *version = argv[1];
    size_t cap = 256 + strlen(version) + strlen(a.name) + strlen(a.text) +
                 strlen(b.name) + strlen(b.text);
    uint8_t *arena = malloc(cap * 4);
    if (!arena) return 1;
    uint8_t *first = arena + cap, *second = first + cap, *parent = second + cap;
    uint8_t work[VIVE_DOCUMENT_WORK_BYTES];
    struct vive_genesis_result identity;
    uint64_t a_size, b_size, parent_size;
    bool ok = vive_document_genesis(
        (const uint8_t *)version, strlen(version), count,
        (const uint8_t *)a.name, strlen(a.name), a.kind, a.number,
        (const uint8_t *)a.text, strlen(a.text),
        (const uint8_t *)b.name, strlen(b.name), b.kind, b.number,
        (const uint8_t *)b.text, strlen(b.text),
        arena, cap, first, cap, second, cap, parent, cap, work, sizeof work,
        (uint8_t *)&identity, sizeof identity, &a_size, &b_size, &parent_size);
    if (ok) {
        block("field_a", work + VIVE_DOCUMENT_FIRST_CID, first, a_size);
        if (count == 2) block("field_b", work + VIVE_DOCUMENT_SECOND_CID, second, b_size);
        block("parent", identity.cid, parent, parent_size);
        printf("cid %.*s\n", (int)sizeof identity.cid_text, (const char *)identity.cid_text);
        printf("docid %.*s\n", (int)sizeof identity.docid_text, (const char *)identity.docid_text);
    }
    free(arena);
    if (!ok) fputs("could not encode the unsigned document genesis\n", stderr);
    return ok && !ferror(stdout) ? 0 : 1;
}
