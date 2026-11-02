/* The source drains every original word outside its marked sort. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
bool sort_clock_begin(uint64_t cut) { (void)cut; return true; }
bool sort_clock_end(uint64_t cut) { (void)cut; return true; }
bool sort_capture_word(uint64_t word) { return fwrite(&word, sizeof(word), 1, stdout) == 1; }
extern bool vive_sort_case(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    uint64_t n = strtoull(argv[1], NULL, 10), cut = strtoull(argv[2], NULL, 10);
    uint64_t half = strtoull(argv[3], NULL, 10), shape = strtoull(argv[4], NULL, 10);
    uint64_t digest = UINT64_C(0xdeaddeaddeaddead);
    bool ok = vive_sort_case(n, cut, half, shape, &digest);
    fprintf(stderr, "%d %" PRIu64 "\n", ok, digest);
    return ferror(stdout) != 0;
}
