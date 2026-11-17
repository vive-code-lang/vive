/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWR_TEST_ROUNDING_H
#define VIVE_SWR_TEST_ROUNDING_H
#include <fenv.h>
#include <stdlib.h>

static inline void choose_test_rounding(void)
{
    const char *value = getenv("VIVE_SWR_TEST_ROUND");
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    if (value && (value[0] < '0' || value[0] > '3' || value[1] ||
                  fesetround(modes[value[0] - '0'])))
        abort();
}
#endif
