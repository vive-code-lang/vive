/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/aacps.h"
#if PS_CHECKED
#define VIVE_PS_RUNTIME_TABLES
#endif
#if USE_FIXED
#include "libavcodec/aacps_fixed_tablegen.h"
#if PS_CHECKED
#include <psr_tables_fixed_adapter.h>
#endif
#else
#include "libavcodec/aacps_tablegen.h"
#if PS_CHECKED
#include <psr_tables_float_adapter.h>
#endif
#endif

#define WRITE(a) do { \
    printf("%s %zu\n", #a, sizeof(a)); \
    if (fwrite(a, 1, sizeof(a), stdout) != sizeof(a)) return 1; \
} while (0)

int main(void)
{
#if PS_CHECKED
    psr_init_tables();
#else
    ps_tableinit();
#endif
    WRITE(pd_re_smooth); WRITE(pd_im_smooth);
    WRITE(HA); WRITE(HB);
    WRITE(Q_fract_allpass); WRITE(phi_fract);
    WRITE(f20_0_8); WRITE(f34_0_12); WRITE(f34_1_8); WRITE(f34_2_4);
    return ferror(stdout) != 0;
}
