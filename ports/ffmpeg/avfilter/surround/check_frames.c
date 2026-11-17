/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "surround.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static const uint64_t input = 11, output = 22;
static char fail_at, events[64];
static size_t used;
static uint64_t forwarded;

static bool step(char event)
{
    events[used++] = event;
    events[used] = 0;
    return event != fail_at;
}

bool vsr_downstream(uint64_t ctx, uint64_t *code) { *code = 0; return true; }
bool vsr_hop_size(uint64_t ctx, uint64_t *n) { *n = 256; return true; }
bool vsr_take(uint64_t ctx, uint64_t hop, uint64_t *f, uint64_t *code)
{
    *f = input; *code = 1; return step('t');
}
bool vsr_forward_rows(uint64_t ctx, uint64_t f) { assert(f == input); return step('f'); }
bool vsr_lfe_options(uint64_t ctx, uint64_t *requested, uint64_t *present)
{
    *requested = 1; *present = 0; return true;
}
bool vsr_analyze(uint64_t ctx, uint64_t emit_lfe) { assert(!emit_lfe); return step('a'); }
bool vsr_allocate(uint64_t ctx, uint64_t *f)
{
    if (!step('n')) return false;
    *f = output; return true;
}
bool vsr_inverse_rows(uint64_t ctx, uint64_t f) { assert(f == output); return step('i'); }
bool vsr_properties(uint64_t in, uint64_t out)
{
    assert(in == input && out == output); return step('p');
}
bool vsr_free(uint64_t f) { assert(f == input || f == output); return step(f == input ? 'I' : 'O'); }
bool vsr_send(uint64_t ctx, uint64_t f, uint64_t *code)
{
    assert(f == output); *code = forwarded; return step('s');
}
bool vsr_queued(uint64_t ctx, uint64_t *n) { *n = 256; return true; }
bool vsr_ready(uint64_t ctx) { return step('r'); }
bool vsr_stop(uint64_t ctx, uint64_t code) { return false; }
bool vsr_ack(uint64_t ctx, uint64_t *yes, uint64_t *code, uint64_t *pts) { return false; }
bool vsr_publish(uint64_t ctx, uint64_t code, uint64_t pts) { return false; }
bool vsr_wanted(uint64_t ctx, uint64_t *wanted) { return false; }
bool vsr_request(uint64_t ctx) { return false; }

static void run(char failure, uint64_t send_result, bool accepted, uint64_t expected, const char *trace)
{
    uint64_t status;
    used = 0; fail_at = failure; forwarded = send_result;
    assert(vive_surround_activate(1, -11, -12, &status) == accepted);
    assert(!accepted || status == expected);
    assert(!strcmp(events, trace));
}

int main(void)
{
    run('n', 0, true, -12, "tfanI");
    run('a', 0, false, 0, "tfaI");
    run('i', 0, false, 0, "tfaniOI");
    run(0, -31, true, -31, "tfanipIs");
    run(0, 0, true, 0, "tfanipIsr");
    puts("5 frame ownership and scheduler checks passed");
    return 0;
}
