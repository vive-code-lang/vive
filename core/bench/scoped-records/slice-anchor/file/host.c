#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#include "checked.inc"

static int issued;
static unsigned successful_closes, refusals;
static char events[6];
static unsigned event_count;

bool probe_open_file(uint64_t allow, uint64_t *out) {
    events[event_count++] = 'O';
    if (!allow) return false;
    issued = open("/dev/null", O_RDONLY);
    assert(issued >= 0);
    *out = (uint64_t)issued;
    return true;
}

bool probe_close_file(uint64_t handle, uint64_t defer) {
    assert(issued >= 0 && handle == (uint64_t)issued && fcntl(issued, F_GETFD) >= 0);
    if (defer) {
        events[event_count++] = 'R';
        ++refusals;
        return false;
    }
    assert(close(issued) == 0);
    events[event_count++] = 'C';
    ++successful_closes;
    return true;
}

int main(void) {
    for (unsigned allow = 0; allow <= 1; ++allow)
    for (unsigned defer = 0; defer <= 1; ++defer)
    for (unsigned crash = 0; crash <= 1; ++crash) {
        issued = -1;
        event_count = successful_closes = refusals = 0;
        memset(events, 0, sizeof events);
        uint64_t value = UINT64_MAX;
        bool ok = vive_file_case(allow, defer, crash, &value);
        assert(ok == (allow && !crash) && value == (ok ? 1 : UINT64_MAX));
        assert(!strcmp(events, !allow ? "O" : defer ? "ORC" : "OC"));
        assert(successful_closes == allow && refusals == (allow && defer));
        if (issued >= 0) {
            errno = 0;
            assert(fcntl(issued, F_GETFD) == -1 && errno == EBADF);
        }
        printf("%u %u %u %s %s\n", allow, defer, crash, ok ? "ok" : "refused/fault", events);
    }
}
