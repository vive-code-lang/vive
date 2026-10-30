#include "../owned-vector/owner_trace.h"
#include "settled.c"

static uint64_t projected[512], settled[512], fail_project, fail_settle;
static unsigned projections, settlements;

bool settlement_project(uint64_t key) {
    assert(projections < 512);
    projected[projections++] = key;
    return projections != fail_project;
}

bool settlement_release(uint64_t key) {
    assert(settlements < 512);
    settled[settlements++] = key;
    return settlements != fail_settle;
}

void settlement_begin(int denial, uint64_t pf, uint64_t sf) {
    projections = settlements = 0;
    fail_project = pf;
    fail_settle = sf;
    trace_begin(denial);
}

unsigned settlement_attempts(void) { return attempts; }
unsigned settlement_live(void) { return count; }
unsigned settlement_count(bool releasing) { return releasing ? settlements : projections; }
uint64_t settlement_value(bool releasing, unsigned i) { return releasing ? settled[i] : projected[i]; }
