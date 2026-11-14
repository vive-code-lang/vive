#include "CALLER.h"
#include <stdlib.h>

/* Test transport only: unchanged observer entry4 calls the counted worker. */
bool vive_stack408_run4(uint64_t limit, uint64_t mode,
                        uint64_t *tag, uint64_t *payload) {
    return vive_count409_run(limit, mode, tag, payload);
}

/* The count receiver never selects the observer's entry3 route. */
bool vive_stack408_run3(uint64_t flow, uint64_t value,
                        uint64_t *tag, uint64_t *payload) {
    (void)flow;
    (void)value;
    (void)tag;
    (void)payload;
    abort();
}
