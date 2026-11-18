/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <string.h>
#include "modulation.h"

enum { SOURCE = 1, ALLOCATED = 2 };
static char trace[16], refusal;
static size_t n;
static bool writable;

static bool event(char code)
{
    trace[n++] = code;
    return code != refusal;
}

bool vmod_allocate_frame(uint64_t link, uint64_t input, uint64_t *output)
{
    *output = ALLOCATED;
    return event('A');
}
bool vmod_render_plane(uint64_t link, uint64_t input, uint64_t output, uint64_t channel,
                       uint64_t phase, uint64_t cursor, uint64_t *next_wave, uint64_t *next_ring)
{
    assert(input == SOURCE && output == (writable ? SOURCE : ALLOCATED));
    assert(phase == 3 && cursor == 5);
    *next_wave = 8;
    *next_ring = 12;
    return event('0' + channel);
}
bool vmod_commit(uint64_t link, uint64_t wave, uint64_t ring)
{
    assert(wave == 8 && ring == 12);
    return event('C');
}
bool vmod_send_frame(uint64_t link, uint64_t output, uint64_t *status)
{
    assert(output == (writable ? SOURCE : ALLOCATED));
    *status = (uint64_t)-22;
    return event('S');
}
bool vmod_free_frame(uint64_t raw) { return event(raw == SOURCE ? 'i' : 'o'); }

static void frame(bool edit, char refuse, const char *events, int result)
{
    uint64_t status = 0;
    memset(trace, 0, sizeof(trace));
    n = 0;
    writable = edit;
    refusal = refuse;
    bool ok = vive_modulation_frame(0, SOURCE, edit, 2, 3, 5, (uint64_t)-12, &status);
    assert(ok == (result != 0) && !strcmp(trace, events));
    if (ok)
        assert((int64_t)status == result);
}

int main(void)
{
    frame(true, 0, "01CS", -22);
    frame(false, 0, "A01CiS", -22);
    frame(false, 'A', "Ai", -12);
    frame(true, '1', "01i", 0);
    frame(false, '1', "A01oi", 0);
}
