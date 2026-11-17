/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFTOOLS_ARGV_H
#define VIVE_FFTOOLS_ARGV_H

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct FFViveArgs {
    uint8_t *data;
    size_t size;
};

/* Present argv[1..] as consecutive NUL-terminated fields to checked Surface.
   Paths returned as argv indices continue to borrow the original strings. */
static inline bool ff_vive_pack_args(int argc, char *const argv[], struct FFViveArgs *args)
{
    size_t size = 0;
    for (int i = 1; i < argc; ++i) size += strlen(argv[i]) + 1;
    uint8_t *data = malloc(size ? size : 1);
    if (!data) return false;
    uint8_t *at = data;
    for (int i = 1; i < argc; ++i) {
        size_t length = strlen(argv[i]) + 1;
        memcpy(at, argv[i], length);
        at += length;
    }
    *args = (struct FFViveArgs){data, size};
    return true;
}

#endif
