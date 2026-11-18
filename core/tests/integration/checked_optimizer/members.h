// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef TEST_MEMBERS_H
#define TEST_MEMBERS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct payload {
    bool ready;
    uint64_t amount;
};

struct sample {
    uint16_t hits;
#ifdef TEST_POINTER_NAME
    const uint8_t *name;
#else
    uint8_t name[3];
#endif
    struct payload values;
};

struct batch {
    struct {
        size_t size;
        const struct sample *data;
    } active;
    uint64_t observed;
};

#endif
