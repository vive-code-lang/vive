#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include "unit.c"
#include "ring.h"

struct fixture { RING ring; };

struct fixture *state_make(uint64_t n, uint64_t mode) {
    struct fixture *s = malloc(sizeof *s);
    assert(s && MAKE(&s->ring, &n, &mode));
    return s;
}

bool state_query(const struct fixture *s, uint64_t mode, uint64_t *result) {
    const RING *root = &s->ring;
    return TRAVERSE(&root, &mode, result);
}

void state_drop(struct fixture *s) {
    assert(RELEASE(&s->ring));
    free(s);
}
