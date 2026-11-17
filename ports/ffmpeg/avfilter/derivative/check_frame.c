/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <string.h>
#include "derivative.h"

enum { INPUT = 1, OUTPUT = 2 };
static char events[16], fault;
static unsigned count;

static bool event(char code)
{
    events[count++] = code;
    return code != fault;
}

bool vdr_clear_history(uint64_t link)                       { return event('Z'); }
bool vdr_make_history(uint64_t link)                        { return event('H'); }
bool vdr_make_output(uint64_t link, uint64_t in, uint64_t *out)
{
    *out = OUTPUT;
    return event('O');
}
bool vdr_channel(uint64_t link, uint64_t in, uint64_t out, uint64_t ch, uint64_t mode)
{
    assert(in == INPUT && out == OUTPUT && mode == 1);
    return event('0' + ch);
}
bool vdr_free(uint64_t raw)                                { return event(raw == INPUT ? 'i' : 'o'); }
bool vdr_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = (uint64_t)-37;
    return event(raw == INPUT ? 'I' : 'D');
}

static void frame(bool disabled, bool history, char fail_at, const char *trace, int result)
{
    uint64_t status = 0;
    memset(events, 0, sizeof(events));
    count = 0;
    fault = fail_at;
    bool ok = vive_derivative_frame(0, INPUT, disabled, history, 3, 1, (uint64_t)-12, &status);
    assert(strcmp(events, trace) == 0 && ok == (result != 0));
    if (ok)
        assert((int64_t)status == result);
}

int main(void)
{
    frame(true, false, 0, "I", -37);
    frame(true, true, 0, "ZI", -37);
    frame(false, false, 0, "OH012iD", -37);
    frame(false, true, 0, "O012iD", -37);
    frame(false, false, 'O', "Oi", -12);
    frame(false, false, 'H', "OHio", -12);
    frame(false, false, '1', "OH01oi", 0);
}
