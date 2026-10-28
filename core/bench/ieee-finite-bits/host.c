#include <assert.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>

extern bool vive_finite32(uint64_t, uint64_t *);
extern bool vive_finite64(uint64_t, uint64_t *);

int main(void) {
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const int flags[] = { 0, FE_INVALID, FE_DIVBYZERO, FE_INEXACT, FE_OVERFLOW, FE_UNDERFLOW, FE_ALL_EXCEPT };
    unsigned width, i = 0;
    uint64_t bits, finite;
    while (scanf("%u %" SCNu64, &width, &bits) == 2) {
        int mode = modes[i % 4];
        assert(fesetround(mode) == 0 && feclearexcept(FE_ALL_EXCEPT) == 0);
        assert(feraiseexcept(flags[(i / 4) % 7]) == 0);
        int before = fetestexcept(FE_ALL_EXCEPT);
        bool ok = width == 32 ? vive_finite32(bits, &finite) : vive_finite64(bits, &finite);
        assert(ok && fetestexcept(FE_ALL_EXCEPT) == before && fegetround() == mode);
        printf("%" PRIu64 "\n", finite);
        ++i;
    }
}
