/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "dialoguenhance.h"
#include <assert.h>
#include <string.h>

enum { INPUT = 1, OUTPUT = 2 };
static char trace[32], fault;
static unsigned count;
static bool mark(char event) { trace[count++] = event; return event != fault; }
static void begin(char fail) { memset(trace, 0, sizeof(trace)); count = 0; fault = fail; }

bool vde_dimensions(uint64_t link, uint64_t size, uint64_t hop)
{ assert(size == 4096 && hop == 1024); return mark('D'); }
bool vde_reserve_frame(uint64_t link, uint64_t slot, uint64_t n)
{ assert(n == 8196); return mark('a' + slot); }
bool vde_window(uint64_t link, uint64_t *scale) { *scale = 42; return mark('w'); }
bool vde_start_tx(uint64_t link, uint64_t slot, uint64_t scale, uint64_t *status)
{ assert(scale == 42); *status = mark('0' + slot) ? 0 : (uint64_t)-22; return true; }
bool vde_free_window(uint64_t ctx) { return mark('w'); }
bool vde_free_frame(uint64_t ctx, uint64_t slot) { return mark('a' + slot); }
bool vde_free_tx(uint64_t ctx, uint64_t slot) { return mark('0' + slot); }

bool vde_output_status(uint64_t link, uint64_t *code) { *code = 0; return true; }
bool vde_stop_input(uint64_t link, uint64_t code) { assert(0); return false; }
bool vde_take(uint64_t link, uint64_t hop, uint64_t *src, uint64_t *why)
{ *src = INPUT; *why = (uint64_t)-5; return mark('t'); }
bool vde_new(uint64_t link, uint64_t hop, uint64_t *out) { *out = OUTPUT; return mark('n'); }
bool vde_analyse(uint64_t link, uint64_t in, uint64_t out, uint64_t ch)
{ assert(in == INPUT && out == OUTPUT); return mark('l' + ch); }
bool vde_transform(uint64_t link, uint64_t slot) { return mark('0' + slot); }
bool vde_spectral(uint64_t link) { return mark('s'); }
bool vde_synthesize(uint64_t link, uint64_t out) { return mark('c'); }
bool vde_properties(uint64_t in, uint64_t out) { return mark('p'); }
bool vde_offer(uint64_t link, uint64_t raw, uint64_t *code)
{ assert(raw == OUTPUT); *code = (uint64_t)-32; return mark('F'); }
bool vde_drop(uint64_t raw) { return mark(raw == INPUT ? 'i' : 'o'); }
bool vde_queued(uint64_t link, uint64_t *count) { assert(0); return false; }
bool vde_ack(uint64_t link, uint64_t *code, uint64_t *pts) { assert(0); return false; }
bool vde_publish(uint64_t link, uint64_t code, uint64_t pts) { assert(0); return false; }
bool vde_ready(uint64_t link) { assert(0); return false; }
bool vde_wanted(uint64_t link) { assert(0); return false; }
bool vde_request(uint64_t link) { assert(0); return false; }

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
