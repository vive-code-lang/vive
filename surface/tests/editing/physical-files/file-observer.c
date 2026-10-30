#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_result(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
static FILE *held;
static uint64_t id;
static char events[64];
static unsigned count;

static void event(char kind, uint64_t value) {
    if (count == 2) abort();
    if (!count) snprintf(events, sizeof events, "%c%" PRIu64, kind, value);
    else {
        size_t used = 0;
        while (events[used]) ++used;
        snprintf(events + used, sizeof events - used, ",%c%" PRIu64, kind, value);
    }
    ++count;
}

bool terminal_open(uint64_t request, uint64_t *descriptor, uint64_t *code) {
    event('A', request);
    if (request == 249 || request == 250) {
        *code = request == 249 ? 0 : 5;
        return false;
    }
    if (held) abort();
    held = tmpfile();
    if (!held || fputc((int)request, held) == EOF) abort();
    rewind(held);
    id = request;
    *descriptor = request;
    return true;
}

bool terminal_close(uint64_t descriptor, uint64_t *code) {
    if (!held || descriptor != id || fgetc(held) != (int)id) abort();
    event('C', id);
    if (fclose(held)) abort();
    held = NULL;
    *code = id == 99 ? 5 : 0;
    return id != 99;
}

int main(void) {
    uint64_t a, b, mode;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64, &a, &b, &mode) == 3) {
        uint64_t tag = 111, payload = 222;
        count = 0; events[0] = 0;
        bool returned = vive_result(a,b,mode,&tag,&payload);
        printf("%d %" PRIu64 " %" PRIu64 " %d %s\n", returned,tag,payload,held != NULL,events);
        if (held) return 4;
    }
    return ferror(stdin) != 0;
}
