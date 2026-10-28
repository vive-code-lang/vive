// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_BLOCK_CLI_H
#define VIVE_DEFRADB_BLOCK_CLI_H

#include "genesis_block.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct field {
    const char *name;
    enum vive_genesis_field_kind kind;
    uint64_t number;
    const char *text;
};

static bool parse_i64(const char *arg, uint64_t *bits) {
    char *end;
    errno = 0;
    intmax_t value = strtoimax(arg, &end, 10);
    if (errno || end == arg || *end || value < INT64_MIN || value > INT64_MAX) return false;
    *bits = (uint64_t)value;
    return true;
}

static bool parse_field(char **args, struct field *field) {
    field->name = args[0];
    if (strcmp(args[1], "string") == 0) {
        field->kind = VIVE_GENESIS_STRING;
        field->text = args[2];
        return true;
    }
    if (strcmp(args[1], "int") != 0) return false;
    field->kind = VIVE_GENESIS_INT;
    return parse_i64(args[2], &field->number);
}

static void hex(const uint8_t *bytes, size_t len) {
    for (size_t i = 0; i < len; ++i) printf("%02x", (unsigned)bytes[i]);
}

static void block(const char *role, const uint8_t *frame, const uint8_t *body, size_t len) {
    printf("%s ", role);
    hex(frame, 36);
    putchar(' ');
    hex(body, len);
    putchar('\n');
}

#endif
