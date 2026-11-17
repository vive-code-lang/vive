/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "amplitude.h"
#include <assert.h>
#include <string.h>

static char events[16];
static unsigned used;
static char refuse;

static void event(char c) { events[used++] = c; }

bool vamp_allocate(uint64_t job, uint64_t input, uint64_t *out)
{
    event('A');
    *out = 2;
    return refuse != 'A';
}
bool vamp_plane(uint64_t job, uint64_t input, uint64_t out, uint64_t index)
{
    event('0' + index);
    return refuse != 'P' || index == 0;
}
bool vamp_free(uint64_t raw)
{
    event(raw == 1 ? 'i' : 'o');
    return true;
}
bool vamp_send(uint64_t job, uint64_t raw, uint64_t *result)
{
    event(raw == 1 ? 'I' : 'O');
    *result = (uint64_t)-37;
    return true;
}

static void check(bool writable, char failure, const char *expected, bool ok, int64_t status)
{
    uint64_t result = 0;
    refuse = failure;
    used = 0;
    bool success = vive_amplitude_frame(0, 1, 2, writable, (uint64_t)-12, &result);
    events[used] = '\0';
    assert(strcmp(events, expected) == 0 && success == ok);
    if (ok)
        assert((int64_t)result == status);
}

int main(void)
{
    check(true, 0, "01I", true, -37);
    check(false, 0, "A01iO", true, -37);
    check(false, 'A', "Ai", true, -12);
    check(true, 'P', "01i", false, 0);
    check(false, 'P', "A01oi", false, 0);
    return 0;
}
