#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>
bool sort_clock_begin(uint64_t cut) { (void)cut; CALLGRIND_TOGGLE_COLLECT; return true; }
bool sort_clock_end(uint64_t cut) { (void)cut; CALLGRIND_TOGGLE_COLLECT; return true; }
extern bool vive_sort_case(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    uint64_t digest = 0;
    bool ok = vive_sort_case(strtoull(argv[1], NULL, 10), strtoull(argv[2], NULL, 10),
                             strtoull(argv[3], NULL, 10), strtoull(argv[4], NULL, 10), &digest);
    printf("%d %" PRIu64 "\n", ok, digest);
}
