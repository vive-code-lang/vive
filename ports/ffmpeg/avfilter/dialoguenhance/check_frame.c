/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "dialoguenhance.h"
#include <assert.h>
#include <string.h>

enum { INPUT = 1, OUTPUT = 2 };
static char trace[32], fault;
static unsigned count;
static bool mark(char event) { trace[count++] = event; return event != fault; }
static void begin(char fail) { memset(trace, 0, sizeof(trace)); count = 0; fault = fail; }

bool ff_vive_dialoguenhance_dimensions(uint64_t link, uint64_t size, uint64_t hop)
{ assert(size == 4096 && hop == 1024); return mark('D'); }
bool ff_vive_dialoguenhance_reserve_frame(uint64_t link, uint64_t slot, uint64_t n)
{ assert(n == 8196); return mark('a' + slot); }
bool ff_vive_dialoguenhance_window(uint64_t link, uint64_t *scale) { *scale = 42; return mark('w'); }
bool ff_vive_dialoguenhance_start_tx(uint64_t link, uint64_t slot, uint64_t scale, uint64_t *status)
{ assert(scale == 42); *status = mark('0' + slot) ? 0 : (uint64_t)-22; return true; }
bool ff_vive_dialoguenhance_free_window(uint64_t ctx) { return mark('w'); }
bool ff_vive_dialoguenhance_free_frame(uint64_t ctx, uint64_t slot) { return mark('a' + slot); }
bool ff_vive_dialoguenhance_free_tx(uint64_t ctx, uint64_t slot) { return mark('0' + slot); }

bool ff_vive_dialoguenhance_output_status(uint64_t link, uint64_t *code) { *code = 0; return true; }
bool ff_vive_dialoguenhance_stop_input(uint64_t link, uint64_t code) { assert(0); return false; }
bool ff_vive_dialoguenhance_take(uint64_t link, uint64_t hop, uint64_t *src, uint64_t *why)
{ *src = INPUT; *why = (uint64_t)-5; return mark('t'); }
bool ff_vive_dialoguenhance_new(uint64_t link, uint64_t hop, uint64_t *out) { *out = OUTPUT; return mark('n'); }
bool ff_vive_dialoguenhance_analyse(uint64_t link, uint64_t in, uint64_t out, uint64_t ch)
{ assert(in == INPUT && out == OUTPUT); return mark('l' + ch); }
bool ff_vive_dialoguenhance_transform(uint64_t link, uint64_t slot) { return mark('0' + slot); }
bool ff_vive_dialoguenhance_spectral(uint64_t link) { return mark('s'); }
bool ff_vive_dialoguenhance_synthesize(uint64_t link, uint64_t out) { return mark('c'); }
bool ff_vive_dialoguenhance_properties(uint64_t in, uint64_t out) { return mark('p'); }
bool ff_vive_dialoguenhance_offer(uint64_t link, uint64_t raw, uint64_t *code)
{ assert(raw == OUTPUT); *code = (uint64_t)-32; return mark('F'); }
bool ff_vive_dialoguenhance_drop(uint64_t raw) { return mark(raw == INPUT ? 'i' : 'o'); }
bool ff_vive_dialoguenhance_queued(uint64_t link, uint64_t *count) { assert(0); return false; }
bool ff_vive_dialoguenhance_ack(uint64_t link, uint64_t *code, uint64_t *pts) { assert(0); return false; }
bool ff_vive_dialoguenhance_publish(uint64_t link, uint64_t code, uint64_t pts) { assert(0); return false; }
bool ff_vive_dialoguenhance_ready(uint64_t link) { assert(0); return false; }
bool ff_vive_dialoguenhance_wanted(uint64_t link) { assert(0); return false; }
bool ff_vive_dialoguenhance_request(uint64_t link) { assert(0); return false; }

static void config(char fail, const char *expected, int code)
{
    uint64_t result;
    begin(fail);
    assert(vive_dialogue_config(0, 96000, (uint64_t)-12, &result));
    assert((int64_t)result == code && !strcmp(trace, expected));
}
static void frame(char fail, const char *expected, int code)
{
    uint64_t result;
    begin(fail);
    assert(vive_dialogue_activate(0, 1024, (uint64_t)-12, (uint64_t)-99, &result));
    assert((int64_t)result == code && !strcmp(trace, expected));
}
int main(void)
{
    config('b', "Dabcdef", -12);
    config('w', "Dabcdefw", -12);
    config('1', "Dabcdefw01", -22);
    config(0, "Dabcdefw012", 0);
    begin(0);
    assert(vive_dialogue_close(0) && !strcmp(trace, "wabcdef012"));
    frame('t', "t", -5);
    frame('n', "tni", -12);
    frame('s', "tnl0m1soi", -99);
    frame(0, "tnl0m1s2cpFi", -32);
}
