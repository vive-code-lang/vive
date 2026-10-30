#include "../owned-vector/owner_trace.h"
#include "wide.c"

static uint64_t projected_ids[4096];
static unsigned calls;

bool wide_projected(uint64_t id) {
    assert(calls < 4096);
    projected_ids[calls++] = id;
    return true;
}

void wide_begin(int denial) {
    calls = 0;
    trace_begin(denial);
}

unsigned wide_attempts(void) { return attempts; }
unsigned wide_live(void) { return count; }
unsigned wide_calls(void) { return calls; }
uint64_t wide_id(unsigned i) { return projected_ids[i]; }
