/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <stdio.h>
#include "audio_dynamics.h"

enum { INPUT, SIDE, OUTPUT, ORIGINAL };
static unsigned released, emitted, requests, copied, processed, pending, reads;
static unsigned queued[2];
static int fail_link, refuse;

static void reset(void)
{
    released = emitted = requests = copied = processed = pending = reads = 0;
    queued[0] = queued[1] = 0;
    fail_link = -1;
    refuse = 0;
}

bool vdy_downstream(uint64_t ctx, uint64_t *code) { *code = 0; return true; }
bool vdy_stop(uint64_t ctx, uint64_t i, uint64_t code) { return true; }
bool vdy_take(uint64_t ctx, uint64_t i, uint64_t *code, uint64_t *frame)
{
    *code = (pending & (1u << i)) ? 1 : 0;
    if (i == 1 && refuse) *code = (uint64_t)(int64_t)refuse;
    *frame = ORIGINAL + i;
    return true;
}
bool vdy_enqueue(uint64_t ctx, uint64_t i, uint64_t frame) { queued[i] += 3; return true; }
bool vdy_buffered(uint64_t ctx, uint64_t i, uint64_t *n) { *n = queued[i]; return true; }
bool vdy_allocate(uint64_t ctx, uint64_t link, uint64_t count, uint64_t *raw)
{
    *raw = link;
    return (int)link != fail_link;
}
bool vdy_read(uint64_t ctx, uint64_t i, uint64_t frame, uint64_t n)
{
    assert(frame == i && n <= queued[i]);
    reads |= 1u << i;
    queued[i] -= n;
    return true;
}
bool vdy_copy_props(uint64_t in, uint64_t out)
{
    assert(in == ORIGINAL && out == OUTPUT);
    ++copied;
    return true;
}
bool vdy_time_step(uint64_t ctx, uint64_t n, uint64_t *pts, uint64_t *delta)
{
    *pts = 711; *delta = n; return true;
}
bool vdy_stamp(uint64_t ctx, uint64_t dest, uint64_t stamp, uint64_t next)
{
    assert(dest == OUTPUT && stamp == 711 && next == 714);
    return true;
}
bool vdy_render(uint64_t ctx, uint64_t in, uint64_t sc, uint64_t out)
{
    assert((in == ORIGINAL && sc == ORIGINAL) || (in == INPUT && sc == SIDE && out == OUTPUT));
    ++processed;
    return true;
}
bool vdy_free(uint64_t frame)
{
    assert(!(released & (1u << frame)));
    released |= 1u << frame;
    return true;
}
bool vdy_send(uint64_t ctx, uint64_t frame, uint64_t *code)
{
    assert(!(released & (1u << frame)));
    emitted = 1u << frame;
    *code = 0;
    return true;
}
bool vdy_ack(uint64_t ctx, uint64_t i, uint64_t *code, uint64_t *pts) { return false; }
bool vdy_publish(uint64_t ctx, uint64_t code, uint64_t pts) { return true; }
bool vdy_wanted(uint64_t ctx, uint64_t *yes) { *yes = 1; return true; }
bool vdy_request(uint64_t ctx, uint64_t i) { requests |= 1u << i; return true; }

int main(void)
{
    uint64_t code;
    for (int writable = 0; writable < 2; ++writable) {
        reset();
        assert(vive_dynamics_frame(0, ORIGINAL, 3, writable, -12, &code) && code == 0);
        assert(copied == !writable && processed == 1);
        assert(released == (writable ? 0 : 1u << ORIGINAL));
        assert(emitted == (1u << (writable ? ORIGINAL : OUTPUT)));
    }
    reset(); fail_link = OUTPUT;
    assert(vive_dynamics_frame(0, ORIGINAL, 3, false, -12, &code) && (int64_t)code == -12);
    assert(released == 1u << ORIGINAL && !processed && !emitted);

    for (int fail = -1; fail <= OUTPUT; ++fail) {
        reset(); fail_link = fail;
        queued[0] = 3; queued[1] = 5;
        assert(vive_dynamics_activate(0, -12, &code));
        if (fail == -1) {
            assert(code == 0 && released == 3 && emitted == (1u << OUTPUT));
            assert(processed == 1 && requests == 1 && reads == 3);
        } else {
            unsigned prior[] = {1u << OUTPUT, (1u << OUTPUT) | 1u << INPUT, 0};
            assert((int64_t)code == -12 && released == prior[fail] && !emitted && !processed);
            assert(reads == (fail == SIDE ? 1 : 0));
        }
    }
    reset(); pending = 1; refuse = -22;
    assert(vive_dynamics_activate(0, -12, &code) && (int64_t)code == -22);
    assert(released == (1u << ORIGINAL) && !processed && !emitted);
    reset();
    assert(vive_dynamics_activate(0, -12, &code) && code == 0 && requests == 3);
    puts("9 frame, FIFO acquisition, upstream error and demand cases");
    return 0;
}
