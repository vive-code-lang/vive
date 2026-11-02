#include <stdbool.h>
#include <stdint.h>

bool vive_stable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_unstable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_select(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vive_natural(uint64_t n, uint64_t cut, uint64_t side, uint64_t shape,
                  uint64_t operation, uint64_t rank, uint64_t *output) {
    switch (operation) {
    case 0: return vive_unstable(n, cut, side, shape, 0, 0, output);
    case 1: return vive_select(n, cut, side, shape, 0, 0, rank, output);
    case 2: return vive_stable(n, cut, side, shape, 0, 0, output);
    default: return false;
    }
}
