#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

struct fixture;
extern struct fixture *state_make(uint64_t n, uint64_t mode);
extern bool state_query(const struct fixture *, uint64_t mode, uint64_t *result);
extern void state_drop(struct fixture *);

static struct fixture *state;
static void release(void) { state_drop(state); }

bool prepare_query(uint64_t n, uint64_t mode) {
    state = state_make(n, mode);
    return state && atexit(release) == 0;
}

bool run_query(uint64_t n, uint64_t mode, uint64_t *result) {
    (void)n;
    return state_query(state, mode, result);
}
