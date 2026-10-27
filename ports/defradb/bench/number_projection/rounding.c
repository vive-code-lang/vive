#include <fenv.h>
#include <stdbool.h>

/* Rust calls the three generated exports directly. C supplies the host's fenv constants. */
int enter_upward(void) {
    int previous = fegetround();
    return previous >= 0 && fesetround(FE_UPWARD) == 0 ? previous : -1;
}

bool is_upward(void) { return fegetround() == FE_UPWARD; }

bool restore_rounding(int mode) {
    return fesetround(mode) == 0 && fegetround() == mode;
}
