#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>

static unsigned began, ended;
static uint64_t *ids;
static size_t count;

void select_start(void) { ++began; CALLGRIND_START_INSTRUMENTATION; }
void select_stop(void) { CALLGRIND_STOP_INSTRUMENTATION; ++ended; }
unsigned natural_visits(void) { return began == 1 && ended == 1; }

#ifndef RUST_METER
extern bool vive_natural(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool sort_owner_phase(uint64_t point) {
    if (point == 1) select_start(); else select_stop();
    return true;
}
bool natural_read_id(uint64_t id) { ids[count++] = id; return true; }

int main(int argc, char **argv) {
    if (argc != 7) return 1;
    uint64_t args[6], result = 0;
    for (int i = 0; i != 6; ++i) args[i] = strtoull(argv[i + 1], NULL, 10);
    ids = calloc(args[0] + 1, sizeof(*ids));
    if (!ids || !vive_natural(args[0],args[1],args[2],args[3],args[4],args[5],&result)
        || !natural_visits() || count != args[0]) return 2;
    printf("%" PRIu64, result);
    while (count) printf(" %" PRIu64, ids[--count]);
    putchar('\n');
    free(ids);
    return 0;
}
#endif
