/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

struct fixture { uint64_t value; };

struct fixture *state_make(uint64_t n, uint64_t mode) {
    struct fixture *f = malloc(sizeof *f);
    if (f) f->value = n + mode;
    return f;
}

bool state_query(const struct fixture *f, uint64_t mode, uint64_t *digest) {
    void *a = malloc(16);
    void *b = calloc(2, 8);
    void *c = realloc(NULL, 24);
    if (!a || !b || !c) abort();
    c = realloc(c, 48);
    if (!c) abort();
    *digest = f->value + mode;
    free(c);
    free(b);
    free(a);
    return true;
}

void state_drop(struct fixture *f) { free(f); }
