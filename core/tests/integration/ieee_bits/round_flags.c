#include <fenv.h>
static fenv_t saved;
void seed_round(void) {
    feholdexcept(&saved);
    fesetround(FE_DOWNWARD);
    feraiseexcept(FE_DIVBYZERO);
}
int retained_flags(void) {
    int flags = fetestexcept(FE_ALL_EXCEPT);
    int rounded = fegetround() == FE_DOWNWARD;
    fesetenv(&saved);
#if defined(__aarch64__)
    return rounded && flags == FE_DIVBYZERO;
#else
    return rounded && (flags & FE_DIVBYZERO) != 0;
#endif
}
