/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* ISO C long width and floating exception state are host ABI properties. */
#include <fenv.h>
#include <limits.h>
#include "ieee.h"

VV_IEEE_STRICT_BEGIN
bool ff_swr_round_ilp32(uint64_t bits, uint64_t wide, uint64_t *out)
{
#if LONG_MAX == INT32_MAX
    *out = wide ? lrint(vv_ieee_f64(bits)) : lrintf(vv_ieee_f32(bits));
    return true;
#else
    return false;
#endif
}
VV_IEEE_STRICT_END

bool ff_swr_raise_invalid(uint64_t *out)
{
    feraiseexcept(FE_INVALID);
    *out = 0;
    return true;
}
