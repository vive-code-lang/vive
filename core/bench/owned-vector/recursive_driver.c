#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

bool vive_detach(uint64_t depth, uint64_t at, uint64_t *out);

bool vive_wrapped(uint64_t value, uint64_t *out);

int main(void) {
    uint64_t wrapped = 0;
    assert(vive_wrapped(UINT64_MAX, &wrapped) && wrapped == UINT64_MAX);
    const uint64_t depths[] = {0, 1, 2, 5, 17, 48};
    const uint64_t slots[] = {0, 1, 2, 3, UINT64_MAX};
    for (unsigned i = 0; i < sizeof depths / sizeof *depths; ++i) {
        for (unsigned j = 0; j < sizeof slots / sizeof *slots; ++j) {
            uint64_t out = UINT64_MAX;
            bool occupied = depths[i] && slots[j] == 2;
            assert(vive_detach(depths[i], slots[j], &out) == occupied);
            assert(out == (occupied ? depths[i] - 1 : UINT64_MAX));
        }
    }
    return 0;
}
